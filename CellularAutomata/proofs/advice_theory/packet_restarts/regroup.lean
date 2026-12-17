import CellularAutomata.proofs.advice_theory.packet_restarts.skew
import CellularAutomata.proofs.advice_theory.local_horizon.machine

/-!
# Regrouping a promised readout

In the new units the end of the past cone advances by at least eight
per packet in the deadline bound. This leaves room for right-going
coordination signals. The actual release times need not be monotone.
-/

namespace CellularAutomata.PacketRestarts

open CellAutomaton LocalHorizon MarkedPrefix

variable {α Γ β : Type}

abbrev Source (α Γ : Type) (Q : ℕ) := CArtTransducer α (Option (Fin Q → Option Γ))

structure Ready {Q : ℕ} (D κ : ℕ) (C : Source α Γ Q) (w : Word α) (y : Word Γ) where
  time : ℕ → ℕ
  held : ∀ p t : ℕ, C.comp w t p =
    if time p ≤ t then some (SpeedupKx.compress Q (word_to_config y) p) else none
  bound : ∀ p, Q*p < w.length →
    D*(time p+p)+w.length ≤ D*(w.length+κ)+Q*p

def hold [Alphabet β] (C : CArtTransducer α (Option β)) : CArtTransducer α (Option β) :=
  { PacketJoin.C C C with project := fun s => s.latch1 }

theorem hold_at [Alphabet β] (C : CArtTransducer α (Option β)) (w : Word α)
    (p τ : ℕ) (x : β) (h : ∀ t, C.comp w t p = if t = τ then some x else none) (t : ℕ) :
    (hold C).comp w t p = if τ ≤ t then some x else none :=
  PacketJoin.latch1_spec_at C C (word_to_config w) _ _ _ h t

namespace Regroup

variable {q κ : ℕ} [NeZero q] [Alphabet α] [Alphabet Γ]

private def join (parts : Fin 8 → Option (Fin q → Option Γ)) : Option (Fin (8*q) → Option Γ) :=
  if ∀ j, (parts j).isSome then
    some fun i => (parts ⟨i.val/q,(Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr i.isLt⟩).bind
      (· ⟨i.val%q,Nat.mod_lt _ (NeZero.pos _)⟩)
  else none

omit [Alphabet Γ] in
private theorem join_at (y : Word Γ) (p : ℕ) (R : Fin 8 → ℕ) (t : ℕ) :
    join (q := q) (fun j => if R j ≤ t then
        some (SpeedupKx.compress q (word_to_config y) (↑(8*p+j.val : ℕ))) else none) =
      if Finset.univ.sup R ≤ t then some (SpeedupKx.compress (8*q) (word_to_config y) p)
      else none := by
  rw [join]
  split
  next h =>
    have all : ∀ j, R j ≤ t := by simpa using h
    rw [ite_eq_left (Finset.sup_le fun j _ => all j)]
    congr 1
    funext i
    simp only [all,ite_true,Option.bind_some,SpeedupKx.compress]
    apply congrArg (word_to_config y)
    exact_mod_cast show (8*p+i.val/q)*q+i.val%q = p*(8*q)+i.val by
      rw [Nat.add_mul,Nat.add_assoc,Nat.div_add_mod',Nat.mul_comm 8 p,Nat.mul_assoc]
  next h =>
    have no : ¬∀ j, R j ≤ t := by simpa using h
    exact (ite_eq_right (fun le => no fun j => (Finset.le_sup (Finset.mem_univ j)).trans le)).symm

def source (C : Source α Γ q) : Source α Γ (8*q) :=
  (hold (Normalize.raw 8 15 (by decide) α) ⨂ Skew.ca (hold C)).map_project
    fun (gate,parts) => gate.bind fun _ => join parts

variable {valid : Word α → Prop} {A : Advice α Γ}
    (P : PacketProducer q κ valid A)

private def arrivals (w : Word α) (p : ℕ) (j : Fin 8) :=
  8+7*p+j.val+P.release w (8*p+j.val)

private def release (w : Word α) (p : ℕ) :=
  max (15+7*p) (Finset.univ.sup (arrivals P w p))

private theorem held (w : Word α) (ok : valid w) (ne : w ≠ []) (p t : ℕ) :
    (source P.source).comp w t p = if release P w p ≤ t then
      some (SpeedupKx.compress (8*q) (word_to_config (A w)) p) else none := by
  simp only [source,comp_of_map_project,ca_zip_comp,
    hold_at _ w p (15+7*p) _ (fun u => Normalize.raw_spec 15 (by decide)
      (by decide) w ne u p (q := 8)) t,release,max_le_iff]
  split
  next ht =>
    have parts : (Skew.ca (hold P.source)).comp w t p =
        fun j : Fin 8 => if arrivals P w p j ≤ t then
          some (SpeedupKx.compress q (word_to_config (A w)) (↑(8*p+j.val : ℕ))) else none := by
      funext j
      rw [Skew.sample _ w ne p t j (by omega),hold_at _ _ _ _ _ (fun u => P.emits w ok ne u _)]
      simp only [arrivals,show P.release w (8*p+j.val) ≤ t-(8+7*p+j.val) ↔
        8+7*p+j.val+P.release w (8*p+j.val) ≤ t by omega]
    simp only [parts,Option.bind_some,ht,true_and,join_at]
  next ht => simp [ht]

omit [NeZero q] in
private theorem budget {p r n : ℕ} (hq : 2 ≤ q)
    (le : r ≤ κ+(q-1)*packetCount q n) :
    q*(8+8*p+7+r)+n ≤ q*(n+(κ+8*q+16))+8*q*p := by
  have round : q*packetCount q n ≤ n+q := by
    by_cases zero : n = 0
    · simp [packetCount,zero]
    rw [packetCount_of_pos _ _ (by omega),Nat.mul_add_one]
    have := Nat.mul_div_le (n-1) q
    omega
  have cost := Nat.mul_le_mul_left (q-1) round
  have h := Nat.mul_le_mul_left q le
  have eq : (q-1+1)*(n+q) = q*(n+q) := by rw [Nat.sub_add_cancel (by omega)]
  nlinarith only [cost,h,eq,Nat.zero_le (q*q),Nat.zero_le q]

def ready (w : Word α) (ok : valid w) (ne : w ≠ [])
    (outside : ∀ p, w.length ≤ q*p → P.release w p = κ+(q-1)*p) :
    Ready q (κ+8*q+16) (source P.source) w (A w) where
  time := release P w
  held := held P w ok ne
  bound p hp := by
    have hq := P.width_ge_two
    have slow : q*(8+8*p+7+(κ+(q-1)*packetCount q w.length))+w.length ≤
        q*(w.length+(κ+8*q+16))+8*q*p := budget hq le_rfl
    let target := q*(w.length+(κ+8*q+16))+8*q*p
    have fit : ∀ r ≤ 15+7*p, q*(r+p)+w.length ≤ target := by
      intro r hr
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left q (by omega)) _).trans slow
    rw [release]
    rcases le_total (Finset.univ.sup (arrivals P w p)) (15+7*p) with le|le
    · rw [max_eq_left le]
      exact fit _ le_rfl
    rw [max_eq_right le]
    obtain ⟨j,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (arrivals P w p)
    rw [eq,arrivals]
    by_cases pos : q*(8*p+j.val) < w.length
    · have day := P.deadline w ok ne _ ((Normalize.position_lt_count w ne _).mpr pos).le
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left q (by omega)) _).trans slow
    rw [outside _ (by omega),Nat.sub_one_mul]
    have lo := Nat.le_mul_of_pos_left (8*p+j.val) (show 0 < q by omega)
    have sm := Nat.mul_le_mul_left q (show j.val ≤ 7 by omega)
    have part : 8+7*p+j.val+(κ+(q*(8*p+j.val)-(8*p+j.val)))+p ≤
        κ+8+8*q*p+7*q := by nlinarith only [Nat.sub_add_cancel lo,sm]
    have room := Nat.mul_le_mul_left (q-1) hp.le
    have slope : (q-1+1)*w.length = q*w.length ∧ (q-1+1)*(8*q*p) = q*(8*q*p) := by
      rw [Nat.sub_add_cancel (by omega)]; exact ⟨rfl,rfl⟩
    nlinarith only [Nat.mul_le_mul_left q part,room,slope.1,slope.2,
      Nat.zero_le q,Nat.zero_le (q*q)]

end Regroup
end CellularAutomata.PacketRestarts
