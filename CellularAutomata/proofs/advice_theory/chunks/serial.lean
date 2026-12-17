import CellularAutomata.proofs.advice_theory.chunks.collect
import CellularAutomata.proofs.advice_theory.local_horizon.fusion.packets

/-!
# Serializing a packet readout on the leftmost trace

Regroup first to leave room for the ordering wave. A packet sent at
`ready p` arrives at `ready p + p`, strictly after its predecessor.
The trace through `length + startup` includes every occupied packet.
Additional exterior events and silent ticks contribute no letters.
-/

namespace CellularAutomata.Chunks

open CellAutomaton LocalHorizon PacketRestarts

variable {α Γ : Type} {q : ℕ}

def unpack : Option (Packet q Γ) → Word Γ
  | none => []
  | some b => (List.ofFn b).flatMap Option.toList

private theorem letters (y : Word Γ) (q i : ℕ) :
    unpack (some (block q y i)) = (y.drop i).take q := by
  induction q generalizing i with
  | zero => simp [unpack]
  | succ q ih =>
    have tail : (fun j : Fin q => block (q+1) y i j.succ) = block q y (i+1) := by
      funext j
      simp only [block,Fin.val_succ]
      congr 1
      omega
    rw [unpack,List.ofFn_succ,tail,List.flatMap_cons]
    change y[i+0]?.toList ++ unpack (some (block q y (i+1))) = _
    rw [ih,← List.drop_drop,← List.getElem?_drop]
    cases y.drop i <;> simp

private theorem packet (y : Word Γ) (p q : ℕ) :
    unpack (some (SpeedupKx.compress q (word_to_config y) p)) = (y.drop (q*p)).take q := by
  have eq : SpeedupKx.compress q (word_to_config y) p = block q y (q*p) := by
    funext j
    rw [block,← config_at]
    apply congrArg (word_to_config y)
    simp [Nat.mul_comm]
  rw [eq,letters]

private theorem through (a : ℕ → ℕ) (mono : StrictMono a) (f : ℕ → Word Γ)
    (y : Word Γ) (hit : ∀ p, f (a p) = (y.drop (q*p)).take q)
    (quiet : ∀ t, (∀ p, a p ≠ t) → f t = []) (t k : ℕ)
    (cut : ∀ p, a p < t ↔ p < k) :
    (List.range t).flatMap f = y.take (q*k) := by
  induction t generalizing k with
  | zero =>
    have := cut 0
    simp [show k = 0 by omega]
  | succ t ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases h : ∃ p, a p = t
    · obtain ⟨p,hp⟩ := h
      have lo := cut p
      have hi := cut (p+1)
      have later : a p < a (p+1) := mono (Nat.lt_succ_self p)
      have size : k = p+1 := by omega
      rw [ih p (by intro i;rw [← hp,mono.lt_iff_lt]),← hp,hit,size,Nat.mul_succ,List.take_add]
    · have no := not_exists.mp h
      rw [quiet _ no,List.append_nil]
      exact ih _ (fun p => by have := no p;have := cut p;omega)

namespace Serial

def arrival (S : Schedule) (p : ℕ) := S.ready p + p

theorem mono (S : Schedule) : StrictMono (arrival S) := by
  apply strictMono_nat_of_lt_succ
  intro p
  simp only [arrival,Schedule.ready]
  omega

theorem deadline {S : Schedule} {n : ℕ} (b : S.Budget n) {p : ℕ} (hp : S.Q*p < n) :
    arrival S p ≤ n+S.κ := by
  have := b.ready p hp
  apply Nat.le_of_mul_le_mul_left _ (by have := S.width;omega : 0 < S.Q)
  unfold arrival
  omega

variable [Alphabet α] [Alphabet Γ] {D κ : ℕ} (hq : 16 ≤ q) (C : Source α Γ q)
    {w : Word α} {y : Word Γ} (hκ : q ≤ κ) (r : Ready D κ C w y)

def ca (κ : ℕ) := Relay.ca (pulse (Signals.ordered hq C κ))

omit [Alphabet Γ] in
include hκ r in
theorem send (ne : w ≠ []) (t p : ℕ) :
    (pulse (Signals.ordered hq C κ)).comp w t p =
      if t = (Signals.schedule hq hκ r).ready p then
        some (SpeedupKx.compress q (word_to_config y) p) else none :=
  pulse_at _ _ _ _ _ (fun u => Signals.ordered_spec hq C hκ r ne u p) t

include hκ r in
theorem spec (ne : w ≠ []) (len : y.length = w.length) (width : q = 8*D) :
    ((List.range (w.length+κ+1)).map ((ca hq C κ).trace w)).flatMap unpack = y := by
  let S := Signals.schedule hq hκ r
  let a := arrival S
  let f := fun t => unpack ((ca hq C κ).trace w t)
  have hit (p) : f (a p) = (y.drop (q*p)).take q := by
    have here : (ca hq C κ).trace w (a p) = some (SpeedupKx.compress q (word_to_config y) p) := by
      apply Relay.arrives _ _ _ p (by unfold a arrival;omega)
      · rw [send hq C hκ r ne,ite_eq_left (show a p-p = S.ready p by simp [a,arrival])]
      intro j hj ht
      have later : a p < S.ready j+j := mono S hj
      rw [send hq C hκ r ne,ite_eq_right (show a p-j ≠ S.ready j by omega)]
    rw [show f (a p) = _ from congrArg unpack here,packet]
  have quiet (t) (empty : ∀ p, a p ≠ t) : f t = [] := by
    have silent : (ca hq C κ).trace w t = none := by
      apply Relay.silent _ _ _ 0
      intro j _ hj
      have hj' : j ≤ t := by omega
      have missing : S.ready j + j ≠ t := empty j
      rw [send hq C hκ r ne,ite_eq_right (show 0+t-j ≠ S.ready j by omega)]
    exact congrArg unpack silent
  let n := w.length+κ+1
  have stop : ∃ p, n ≤ a p := ⟨n,Nat.le_add_left ..⟩
  let k := Nat.find stop
  have cutoff : n ≤ a k := Nat.find_spec stop
  have cut (p) : a p < n ↔ p < k :=
    ⟨fun hp => lt_of_not_ge fun le => hp.not_ge (cutoff.trans ((mono S).monotone le)),
      fun hp => lt_of_not_ge (Nat.find_min stop hp)⟩
  have enough : y.length ≤ q*k := by
    by_contra! small
    have late : a k ≤ w.length+κ :=
      deadline (r.budget hq hκ width) (by change q*k < w.length;omega)
    omega
  rw [List.flatMap_map]
  exact (through a (mono S) f y hit quiet n k cut).trans (List.take_of_length_le enough)

end Serial

/-- A single ordinary trace, with only a fixed number of extra ticks. -/
theorem serialized [Alphabet α] [Alphabet Γ] {domain : Word α → Prop} {A : Advice α Γ}
    (h : A.IsPacketReadoutOn domain) :
    ∃ (X : Type) (_ : Alphabet X) (C : CArtTransducer α X) (emit : X → Word Γ) (K : ℕ),
      ∀ w, domain w → w ≠ [] → ((List.range (w.length+K)).map (C.trace w)).flatMap emit = A w := by
  obtain ⟨d,k,⟨P⟩⟩ := Fusion.exists_normalized h
  have hd := P.width_ge_two
  let _ : NeZero d := ⟨by omega⟩
  let C := Regroup.source P.source
  let κ := k+8*d+16
  have hq : 16 ≤ 8*d := by omega
  have hk : 8*d ≤ κ := by unfold κ;omega
  refine ⟨_,inferInstance,Serial.ca hq C κ,unpack,κ+1,?_⟩
  intro w hw ne
  have r := Regroup.ready P.toPacketProducer w hw ne (fun p hp =>
    P.exterior w hw ne p (le_of_not_gt fun lt => hp.not_gt
      ((Normalize.position_lt_count w ne p).mp lt)))
  rw [← Nat.add_assoc]
  exact Serial.spec hq C hk r ne (advice_len ..) rfl

end CellularAutomata.Chunks
