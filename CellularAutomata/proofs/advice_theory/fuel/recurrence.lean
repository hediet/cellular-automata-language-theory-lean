import CellularAutomata.proofs.advice_theory.fuel.limit
import CellularAutomata.proofs.advice_theory.fuel.requests

/-!
# All finite output patterns at a single header

Test for a block of consecutive fuel lengths on which every suffix
gives the desired pattern. This is a finite search even when the block
length is specified by an arbitrary total computable function.
-/

namespace CellularAutomata.Fuel

open Encodable

namespace Blocks

private def tails (s d : ℕ) :=
  (List.range (d+1)).flatMap fun j => binaryWords (s+j)

private theorem mem (w : Word Bool) (s d : ℕ) :
    w ∈ tails s d ↔ s ≤ w.length ∧ w.length ≤ s+d := by
  simp only [tails,List.mem_flatMap,List.mem_range,mem_binaryWords]
  constructor
  · rintro ⟨j,hj,eq⟩; omega
  · intro h; exact ⟨w.length-s,by omega,by omega⟩

private theorem tails_primrec : Primrec₂ tails :=
  Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp .snd))
    (binaryWords_primrec.comp (Primrec.nat_add.comp (Primrec.fst.comp .fst) .snd)).to₂

variable (A : Advice Bool Bool)

private def check (z : ℕ × ℕ × ℕ × Word Bool) :=
  (tails z.2.1 z.2.2.1).all fun w =>
    decide (((A (query z.1 w)).drop (z.1+1)).take z.2.2.2.length = z.2.2.2)

private theorem check_primrec (ha : Primrec A.f) : Primrec (check A) := by
  apply Primrec.list_all (tails_primrec.comp (Primrec.fst.comp .snd)
    (Primrec.fst.comp (Primrec.snd.comp .snd)))
  unfold Primrec₂
  have r : Primrec fun z : (ℕ × ℕ × ℕ × Word Bool) × Word Bool => z.1.1 :=
    Primrec.fst.comp .fst
  have v : Primrec fun z : (ℕ × ℕ × ℕ × Word Bool) × Word Bool => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have result := ha.comp (query_primrec.comp r .snd)
  exact (Primrec.eq.comp (Primrec.list_take.comp (Primrec.list_length.comp v)
    (Primrec.list_drop.comp (Primrec.succ.comp r) result)) v).decide

private theorem check_iff (r s d : ℕ) (v : Word Bool) :
    check A (r,s,d,v) ↔ ∀ w : Word Bool, s ≤ w.length → w.length ≤ s+d →
      ((A (query r w)).drop (r+1)).take v.length = v := by
  simp only [check,List.all_eq_true,mem,decide_eq_true_eq,and_imp]

private def word (j : ℕ) : Word Bool := (decode j.unpair.1).getD []

private theorem word_primrec : Primrec word :=
  Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp .unpair)) (.const [])

end Blocks

open Blocks

/-- However fast a computable function grows, one header forces every
finite pattern for arbitrarily late stretches of at least that length.
The header may depend on `d`, not on the pattern or the lower bound. -/
theorem IsUniversalTape.recurrence {A : Advice Bool Bool} (univ : IsUniversalTape A)
    (cl : A.rt_closed) {d : ℕ → ℕ → ℕ} (hd : Computable₂ d) :
    ∃ r > 0, ∀ v : Word Bool, ∀ N, ∃ s ≥ N, ∀ w : Word Bool,
      s ≤ w.length → w.length ≤ s + d r s →
      ((A (query r w)).drop (r+1)).take v.length = v := by
  let start := fun z : ℕ × ℕ × ℕ => z.2.1.unpair.2 + z.2.2
  have j : Primrec fun z : ℕ × ℕ × ℕ => z.2.1 := Primrec.fst.comp .snd
  have hs : Primrec start := Primrec.nat_add.comp (Primrec.snd.comp (Primrec.unpair.comp j))
    (Primrec.snd.comp .snd)
  have pattern := word_primrec.comp j
  have target := (Primrec.list_getD false).comp pattern (Primrec.snd.comp .snd)
  have test := (check_primrec A (A.primrec_of_rt_closed cl)).to_comp.comp
    (Computable.fst.pair (hs.to_comp.pair ((hd.comp .fst hs.to_comp).pair pattern.to_comp)))
  have all : ∃ r > 0, ∀ a, ∃ t, check A (r,a.unpair.2+t,d r (a.unpair.2+t),word a) := by
    apply univ.meets target.to_comp test
    intro r a settle
    have bits (i : Fin (word a).length) : Settles A r i.val ((word a).get i) := by
      simpa [List.getD_eq_getElem?_getD,i.isLt] using settle i.val
    obtain ⟨N,hN⟩ := settled_window bits
    refine ⟨N,(check_iff A _ _ _ _).mpr ?_⟩
    intro w hw _
    change a.unpair.2 + N ≤ w.length at hw
    simpa using hN (query r w) (query_start _ _) (by simp; omega)
  obtain ⟨r,pos,hr⟩ := all
  refine ⟨r,pos,fun v N => ?_⟩
  obtain ⟨t,ht⟩ := hr (Nat.pair (encode v) N)
  simp only [word,Nat.unpair_pair,encodek,Option.getD_some] at ht
  exact ⟨N+t,by omega,(check_iff A _ _ _ _).mp ht⟩

end CellularAutomata.Fuel
