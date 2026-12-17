import CellularAutomata.proofs.advice_theory.local_horizon.guard
import CellularAutomata.proofs.advice_theory.marked_prefix.reversal_packets

namespace CellularAutomata.Fractional.Echo

open CellAutomaton LocalHorizon MarkedPrefix

variable {ι : Type}

/-- Relay every source pulse to the left, spending `d+1` ticks per edge. -/
def wave (d : ℕ) (C : CellAutomaton ι Bool) : CellAutomaton ι Bool where
  Q := C.Q × (Fin (d+1) → Bool)
  embed x := (C.embed x,fun _ => false)
  δ l c r := (C.δ l.1 c.1 r.1, fun j =>
    if hj : j.val = 0 then C.project r.1 || r.2 (Fin.last d)
    else c.2 ⟨j.val-1,by omega⟩)
  project c := C.project c.1 || c.2 (Fin.last d)

theorem wave_spec (d : ℕ) (C : CellAutomaton ι Bool) (x : Config ι) (t p : ℕ) :
    (wave d C).comp x t p = true ↔
      ∃ b u : ℕ, p ≤ b ∧ C.comp x u b = true ∧ t = u+(d+1)*(b-p) := by
  have fst (s : ℕ) (z : ℤ) : ((wave d C).nextt x s z).1 = C.nextt x s z := by
    induction s generalizing z with
    | zero => rfl
    | succ s ih =>
      simp only [nextt_succ,next_apply,wave] at *
      rw [ih,ih,ih]
  have buf (s p : ℕ) (j : Fin (d+1)) :
      ((wave d C).nextt x s p).2 j = true ↔
        ∃ u, s = u+j.val+1 ∧ (wave d C).comp x u (↑(p+1 : ℕ)) = true := by
    induction s generalizing j with
    | zero => simp [nextt_zero,embed_config,wave]
    | succ s ih =>
      rw [nextt_succ,next_apply]
      change (if hj : j.val = 0 then (wave d C).comp x s ((p:ℤ)+1)
        else ((wave d C).nextt x s p).2 ⟨j.val-1,by omega⟩) = true ↔ _
      split
      next h => simp [h]
      next h =>
        rw [ih]
        apply exists_congr; intro u
        exact and_congr (by dsimp; omega) Iff.rfl
  induction t using Nat.strong_induction_on generalizing p with
  | ind t ih =>
    change (C.project ((wave d C).nextt x t p).1 ||
      ((wave d C).nextt x t p).2 (Fin.last d)) = true ↔ _
    rw [Bool.or_eq_true,fst,buf,Fin.val_last]
    constructor
    · rintro (h|⟨u,hu,h⟩)
      · exact ⟨p,t,le_rfl,h,by simp⟩
      obtain ⟨b,v,hb,hv,he⟩ := (ih u (by omega) (p+1)).mp h
      refine ⟨b,v,by omega,hv,?_⟩
      rw [show b-p = b-(p+1)+1 by omega,Nat.mul_add_one]
      omega
    · rintro ⟨b,u,hb,hc,ht⟩
      rcases hb.eq_or_lt with rfl|hlt
      · simp at ht; subst t; exact .inl hc
      rw [show b-p = b-(p+1)+1 by omega,Nat.mul_add_one] at ht
      exact .inr ⟨u+(d+1)*(b-(p+1)),by omega,
        (ih _ (by omega) (p+1)).mpr ⟨b,u,hlt,hc,rfl⟩⟩

/-- At packet `p`, the even input letter says whether to listen, whether
to launch the echo, and whether to return a certificate to the origin. -/
abbrev Tag := Bool × Bool × Bool × Bool

def tag (w : Word Tag) (p : ℕ) := (w[2*p]?).getD (false,false,false,false)

private def raw := Normalize.raw 2 2 (by decide) Tag

private def pulse (f : Tag → Bool) : CArtTransducer Tag Bool :=
  raw.map_project fun packet => (packet.bind fun block => block 0).elim false f

private def held (f : Tag → Bool) : CArtTransducer Tag Bool :=
  { PacketJoin.C raw raw with project := fun c => (c.latch1.bind fun block => block 0).elim false f }

private theorem slot (w : Word Tag) (p : ℕ) :
    SpeedupKx.compress 2 (word_to_config w) p 0 = w[2*p]? := by
  change word_to_config w ((p:ℤ)*2+0) = _
  rw [show (p:ℤ)*2+0 = ↑(2*p : ℕ) by omega]
  by_cases h : 2*p < w.length
  · rw [word_to_config_natcast_eq h,List.getElem?_eq_getElem h]
  simp [word_to_config,List.getElem?_eq_none (by omega : w.length ≤ 2*p)]
  omega

private theorem raw_eq (w : Word Tag) (hne : w ≠ []) (p t : ℕ) :
    raw.comp w t p = if t = 2+p then some (SpeedupKx.compress 2 (word_to_config w) p)
      else none := by
  simpa [raw] using Normalize.raw_spec (q := 2) 2 (by decide) (by decide) w hne t p

private theorem pulse_eq (f : Tag → Bool) (hf : f (false,false,false,false) = false)
    (w : Word Tag) (hne : w ≠ []) (p t : ℕ) :
    (pulse f).comp w t p = true ↔ t = 2+p ∧ f (tag w p) := by
  rw [pulse,comp_of_map_project,raw_eq w hne]
  split <;> simp_all [tag,slot]
  cases w[2*p]? <;> simp [hf]

private theorem held_eq (f : Tag → Bool) (hf : f (false,false,false,false) = false)
    (w : Word Tag) (hne : w ≠ []) (p t : ℕ) :
    (held f).comp w t p = true ↔ 2+p ≤ t ∧ f (tag w p) := by
  change (((PacketJoin.C raw raw).nextt w t p).latch1.bind fun block => block 0).elim false f =
    true ↔ _
  rw [PacketJoin.latch1_spec_at _ _ _ _ _ _ (raw_eq w hne p)]
  split <;> simp_all [tag,slot]
  cases w[2*p]? <;> simp [hf]

def launch (x : Tag) := x.2.1
def returnBit (x : Tag) := x.2.2.1

private def listen (d : ℕ) (f : Tag → Bool) :=
  (held f ⨂ wave d (pulse launch)).map_project fun (on,signal) => on && signal

private theorem listen_eq (d : ℕ) (f : Tag → Bool) (hf : f (false,false,false,false) = false)
    (w : Word Tag) (hne : w ≠ []) (p t : ℕ) :
    (listen d f).comp w t p = true ↔
      f (tag w p) ∧ ∃ b, p ≤ b ∧ launch (tag w b) ∧ t = 2+b+(d+1)*(b-p) := by
  simp only [listen,comp_of_map_project,ca_zip_comp,Bool.and_eq_true,held_eq f hf w hne,
    wave_spec,pulse_eq launch rfl w hne]
  constructor
  · rintro ⟨⟨_,h⟩,b,u,hb,⟨rfl,h'⟩,ht⟩
    exact ⟨h,b,hb,h',ht⟩
  · rintro ⟨h,b,hb,h',ht⟩
    exact ⟨⟨by omega,h⟩,b,2+b,hb,⟨rfl,h'⟩,ht⟩

def test := wave 0 (listen 4 returnBit)

theorem test_eq (w : Word Tag) (hne : w ≠ []) :
    test.trace w (w.length-1) = true ↔
      ∃ a b, returnBit (tag w a) ∧ a ≤ b ∧ launch (tag w b) ∧
        w.length = 3+2*b+4*(b-a) := by
  change (wave 0 (listen 4 returnBit)).comp w (w.length-1) (↑(0:ℕ)) = true ↔ _
  rw [wave_spec]
  simp only [listen_eq 4 returnBit rfl w hne]
  constructor
  · rintro ⟨a,u,_,⟨ha,b,hab,hb,hu⟩,h⟩
    exact ⟨a,b,ha,hab,hb,by omega⟩
  · rintro ⟨a,b,ha,hab,hb,h⟩
    exact ⟨a,2+b+5*(b-a),by omega,⟨ha,b,hab,hb,rfl⟩,by omega⟩

private def bypass := raw.map_project fun packet =>
  packet.any (fun block => !(block 0).elim false Prod.fst)

def clock := (bypass ⨂ listen 1 Prod.fst).map_project fun (skip,signal) => signal || skip

theorem clock_eq (w : Word Tag) (hne : w ≠ []) (p t : ℕ) :
    clock.comp w t p = true ↔
      ((tag w p).1 ∧ ∃ b, p ≤ b ∧ launch (tag w b) ∧ t = 2+b+2*(b-p)) ∨
      (t = 2+p ∧ (tag w p).1 = false) := by
  rw [clock,comp_of_map_project,ca_zip_comp,Bool.or_eq_true,listen_eq _ _ rfl w hne,
    bypass,comp_of_map_project,raw_eq w hne]
  apply or_congr Iff.rfl
  split <;> simp_all [tag,slot]
  cases w[2*p]? <;> simp

end CellularAutomata.Fractional.Echo
