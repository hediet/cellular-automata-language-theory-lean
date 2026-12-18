import CellularAutomata.proofs.uniform_local.pace.guards
import CellularAutomata.proofs.uniform_local.pace.stem

/-!
# One causal lift pins all high copies, not just a chosen query

An early tip with a correct prefix forces a long chain of different
correct predictions: descend its right edge without losing any letters.
There are linearly many registers on each arrival frame, but a high tip
uses linearly many of them. The growing-bank budget bounds the lead by
a constant. The same lift works for every prefix of every input.
-/

namespace CellularAutomata.UniformLocal.Pace

open Visibility
open Motion (arrival)

variable {α β : Type} (T : Machine α β)

def Anchored (L : ℕ) (v : Word (Input α)) :=
  ∀ t p i h y, Holds T v t p i h y → 3*y.length ≤ 4*(h+1) →
    ∀ k ≤ v.length, (v.take k).map Prod.snd <+: (y.map Prod.fst).map Prod.snd →
      k ≤ arrival t p + 1 + L

namespace Anchor

private abbrev Site := ℕ × Bool × T.Slot

private def pool (x : ℕ) : Finset (Site T) := Finset.range x ×ˢ Finset.univ

private def forecast (v : Word (Input α)) (z : Site T) :=
  let d := v.length-1-z.1
  let p : ℤ := if z.2.1 then d else -↑d
  ((contents T v z.1 p z.2.2).map Prod.fst).map Prod.snd

private def site (s : ℕ) (p : ℤ) (i : T.Slot) : ℕ × Site T :=
  (arrival s p+1,s,decide (0 ≤ p),i)

private theorem size (x : ℕ) : (pool T x).card = x*(2*Fintype.card T.Slot) := by
  simp [pool]

variable [Alphabet α] [Alphabet β] {T} {v : Word (Input α)}

omit [Alphabet α] [Alphabet β] in
private theorem read {s e : ℕ} {p : ℤ} {i : T.Slot} {y : Word (Output α β)}
    (inside : arrival s p < v.length) (hit : Holds T v s p i e y) (len : y.length ≤ 2*e+1) :
    let z := site T s p i
    z.2 ∈ pool T z.1 ∧ forecast T (v.take z.1) z.2 = (y.map Prod.fst).map Prod.snd := by
  simp only [site,pool,Finset.mem_product,Finset.mem_range,Finset.mem_univ,and_true]
  have full : (v.take (arrival s p+1)).length = arrival s p+1 :=
    List.length_take_of_le inside
  have pos : (if decide (0 ≤ p) then (↑(arrival s p+1-1-s) : ℤ)
      else -↑(arrival s p+1-1-s)) = p := by
    simp only [arrival,decide_eq_true_eq]
    split <;> omega
  refine ⟨by unfold arrival;omega,?_⟩
  simp only [forecast,full,pos,contents]
  rw [← same_run T (List.take_prefix _ v) (by rw [full];exact Nat.lt_succ_self _),
    hit,tip_payload _ _ len]

private theorem pin {D : ℕ} (cost : Bounds T D) (ok : Guards.Budget (forecast T) (pool T) v) :
    Anchored T (8*(8*(D+1))*(2*Fintype.card T.Slot)+4) v := by
  intro t p i h y hit high k le matchBits
  by_cases small : k ≤ 4
  · omega
  let x := arrival t p+1
  by_cases before : x ≤ k
  case neg => unfold x at before;omega
  have long : k ≤ y.length := by
    have := matchBits.length_le
    rwa [List.length_map,List.length_map,List.length_map,List.length_take_of_le le] at this
  let b := 8*(D+1)
  let m := k/b
  have room (d : Fin (m+1)) : 8*(D*d.val) ≤ k := by
    have low : d.val ≤ m := Nat.le_of_lt_succ d.isLt
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (by unfold b;omega : 8*D ≤ b) low).trans (Nat.mul_div_le ..)
  choose s q j e time lo hi depth _ holds using fun d : Fin (m+1) =>
    descend_right cost hit d (by have := room d;omega)
  let sites := fun d => site T (s d) (q d) (j d)
  have inj : Function.Injective sites := by
    intro u l eq
    have same : s u = s l := congrArg (fun z => z.2.1) eq
    apply Fin.ext
    have := time u
    have := time l
    omega
  have pay := ok k le x before (m+1) sites inj (fun d => by
    have := time d
    have := lo d
    have := hi d
    have limit : arrival (s d) (q d)+1 ≤ x := by unfold x arrival;omega
    have := depth d
    have := room d
    obtain ⟨mem,eq⟩ := read (by omega) (holds d) (by omega)
    exact ⟨limit,mem,eq.symm ▸ matchBits⟩)
  rw [size] at pay
  have width : k ≤ (m+1)*b := by
    have := Nat.div_add_mod k b
    have := Nat.mod_lt k (by unfold b;omega : 0 < b)
    rw [mul_comm,Nat.mul_succ]
    unfold m
    omega
  have gap : k-x+2 ≤ 8*b*(2*Fintype.card T.Slot) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1 from Nat.succ_pos m)
    exact pay.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ width)).trans_eq (by ac_rfl))
  unfold x b at gap
  omega

end Anchor

open Anchor in
theorem anchor [Alphabet α] [Alphabet β] :
    ∃ L, ∃ G : Advice α (Input α), G.causal ∧ (∀ w, (G w).map Prod.fst = w) ∧
      ∀ w, Anchored T L (G w) := by
  obtain ⟨D,cost⟩ := bounded T
  obtain ⟨G,causal,raw,ok⟩ := Guards.causal_budget (forecast T) (pool T)
    (by intro x y le;simp only [size];exact Nat.mul_le_mul_right _ le)
  exact ⟨_,G,causal,raw,fun w => pin cost (ok w)⟩

end CellularAutomata.UniformLocal.Pace
