import CellularAutomata.proofs.advice_theory.chunks.dealing
import CellularAutomata.proofs.advice_theory.chunks.gauge

/-!
# Cutting a flat suffix stream into records

Within each job the letters arrive last first. The last short group
of that stream is the *first* group in forward playback. A cap drops
some of the leading letters of a group before reversal.
-/

namespace CellularAutomata.Advice.Unary.Edges

open MenuLinks

variable {I β : Type} {R n t : ℕ} (e : Edges I β)

def stock : ℕ → Word β
  | 0 => []
  | n+1 => stock n ++ (e.label (n+1)).reverse

def raw [Inhabited β] (l : Word β) (p : ℕ) := l[p]?.getD default

abbrev Gauge (I : Type) := ℕ × (Option I → ℕ)

def gauge (m : Gauge I) (p : ℕ) := (Unary.segment m.1 p,fun i => Unary.segment (m.2 i) p)

def debt (n a : ℕ) : Gauge I := (a,fun i => a-e.limit n i)

def bill (n : ℕ) := e.debt n (e.label n).length

def spend (R : ℕ) (m : Gauge I) : Gauge I := (m.1-R,fun i => m.2 i-R)

def group (a : Fin R → β) (l s : Fin (R+1)) : Piece β R :=
  ⟨(((List.ofFn a).take l.val).drop s.val).reverse,by
    rw [List.length_reverse,List.length_drop,List.length_take,List.length_ofFn]; omega⟩

variable [Inhabited β]

def deal (R : ℕ) (m : Gauge I) (w : Word β) : Card I β R :=
  fun i => group (fun j => raw w j.val) (cut R m.1) (cut R (m.2 i))

private theorem front (x w : Word β) (R : ℕ) :
    (List.ofFn fun j : Fin R => raw (x ++ w) j.val).take (min R x.length) =
      x.take R := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.length_take] at hi
  simp [raw,List.getElem?_append_left (by omega : i < x.length),
    List.getElem?_eq_getElem (by omega : i < x.length)]

private theorem unwind (x w : Word β) (a : ℕ) (hi : a ≤ x.length) (l : ℕ) :
    (((List.ofFn fun j : Fin R => raw ((x.take a).reverse ++ w) j.val).take (min R a)).drop
        (min R (a-l))).reverse =
      ((x.take l).take a).drop (a-R) := by
  have len : (x.take a).reverse.length = a := by simp [hi]
  have head := front (x.take a).reverse w R
  rw [len] at head
  rw [head]
  apply List.ext_getElem
  · simp only [List.length_reverse,List.length_drop,List.length_take]
    omega
  intro i left right
  simp only [List.length_reverse,List.length_drop,List.length_take] at left right
  rw [List.getElem_reverse,List.getElem_drop,List.getElem_take,List.getElem_reverse,
    List.getElem_take,List.getElem_drop,List.getElem_take,List.getElem_take]
  congr 1
  simp only [List.length_reverse,List.length_drop,List.length_take]
  omega

omit [Inhabited β] in
private theorem tail (x w : Word β) (a : ℕ) (hi : a ≤ x.length) (R : ℕ) :
    ((x.take a).reverse ++ w).drop (min R a) = (x.take (a-R)).reverse ++ w := by
  rw [List.drop_append_of_le_length (by simp; omega : min R a ≤ (x.take a).reverse.length),
    List.drop_reverse,List.take_take,List.length_take]
  rw [show min (min a x.length - min R a) a = a-R by omega]

omit [Inhabited β] in
private theorem less (le : t+1 ≤ n) :
    e.amount R t n = e.amount R (t+1) n-R := by
  rw [amount,amount,show n-t = n-(t+1)+1 by omega,Nat.mul_succ]
  omega

private theorem dealt (w : Word β) (le : t+1 ≤ n) :
    let a := e.amount R (t+1) n
    deal R (e.debt n a) (((e.label n).take a).reverse ++ w) =
      e.appendage R t n := by
  funext i
  apply Subtype.ext
  simp only [appendage,Edges.segment,less e le]
  exact unwind (R := R) (e.label n) w _ (Nat.sub_le ..) _

structure Spool (I β : Type) (R : ℕ) where
  jobs : ℕ
  tick : ℕ
  meter : Gauge I
  data : Word β
  out : Word (Token I β R)

namespace Spool

def idle : Gauge I := (0,fun _ => 0)

def step (x : Spool I β R) : Spool I β R :=
  if 0 < x.meter.1 then
    {x with meter := spend R x.meter, data := x.data.drop (min R x.meter.1),
            out := .inl (deal R x.meter x.data) :: x.out}
  else if 0 < x.jobs then
    ⟨x.jobs-1,x.tick+1,e.bill (x.tick+1),x.data,.inr (e.header (x.tick+1)) :: x.out⟩
  else x

variable {e} (ok : e.Valid) (pos : 0 < R)

include ok pos in
private theorem pay (jobs : ℕ) (w : Word β) (l : Word (Token I β R))
    (hn : 0 < n) (le : t ≤ n) :
    let a := e.amount R t n
    ∃ k ≤ a, (step e)^[k] (⟨jobs,n,e.debt n a,((e.label n).take a).reverse ++ w,l⟩ :
      Spool I β R) = ⟨jobs,n,idle,w,(e.deck R n t).reverse.map Sum.inl ++ l⟩ := by
  dsimp only
  induction t using Nat.strong_induction_on generalizing l with
  | ind t ih =>
    by_cases z : e.amount R t n = 0
    · refine ⟨0,by omega,?_⟩
      simp [z,(deck_empty ok pos hn).mpr z,debt,idle]
    cases t with
    | zero =>
      exact False.elim (z ((deck_empty ok pos hn).mp rfl))
    | succ t =>
      obtain ⟨k,small,done⟩ := ih t (by omega) (.inl (e.appendage R t n) :: l) (by omega)
      have budget := less (R := R) e le
      refine ⟨k+1,by omega,?_⟩
      have shift : spend R (e.debt n (e.amount R (t+1) n)) = e.debt n (e.amount R t n) := by
        rw [budget]
        exact Prod.ext rfl (funext fun i => by simp [spend,debt]; omega)
      have active : R*(n-(t+1)) < (e.label n).length := by unfold amount at z; omega
      rw [Function.iterate_succ_apply,step]
      dsimp only
      rw [ite_eq_left (show 0 < (e.debt n (e.amount R (t+1) n)).1 from Nat.pos_of_ne_zero z),
        shift,deck,ite_eq_left active,List.reverse_cons,List.map_append,List.append_assoc]
      have consume := tail (e.label n) w (e.amount R (t+1) n) (Nat.sub_le ..) R
      rw [← budget] at consume
      have card := dealt (R := R) e w le
      dsimp only at card
      rw [card]
      simp only [debt,consume,List.map_singleton,List.singleton_append]
      exact done

def beginAt (e : Edges I β) (R N : ℕ) : Spool I β R :=
  ⟨N,0,idle,e.stock N,[]⟩

def endAt (e : Edges I β) (R jobs t : ℕ) (w : Word β) : Spool I β R :=
  ⟨jobs,t,idle,w,e.script R t⟩

include ok pos in
theorem finish (N k : ℕ) (time : N + ∑ n ∈ Finset.range (N+1), (e.label n).length ≤ k) :
    (step e)^[k] (beginAt e R N) = endAt e R 0 N [] := by
  have run (m jobs : ℕ) (w : Word β) :
      ∃ j ≤ m + ∑ n ∈ Finset.range (m+1), (e.label n).length,
        (step e)^[j] (⟨m+jobs,0,idle,e.stock m ++ w,[]⟩ : Spool I β R) =
          endAt e R jobs m w := by
    induction m generalizing jobs w with
    | zero => exact ⟨0,Nat.zero_le _,by rw [Nat.zero_add]; rfl⟩
    | succ m ih =>
      obtain ⟨i,hi,before⟩ := ih (jobs+1) ((e.label (m+1)).reverse ++ w)
      obtain ⟨j,hj,after⟩ := pay (n := m+1) ok pos jobs w (.inr (e.header (m+1)) :: e.script R m)
        (Nat.succ_pos m) le_rfl
      simp only [amount,Nat.sub_self,Nat.mul_zero,Nat.sub_zero,List.take_length] at hj after
      rw [Finset.sum_range_succ _ (m+1)]
      refine ⟨j+1+i,by omega,?_⟩
      rw [Function.iterate_add_apply,stock,List.append_assoc,
        show m+1+jobs = m+(jobs+1) by omega,before,Function.iterate_succ_apply]
      have one : step e (endAt e R (jobs+1) m ((e.label (m+1)).reverse ++ w)) =
          ⟨jobs,m+1,e.bill (m+1),(e.label (m+1)).reverse ++ w,
            .inr (e.header (m+1)) :: e.script R m⟩ := by
        simp [step,endAt,idle]
      rw [one]
      simpa only [endAt,script,record,List.append_assoc,List.singleton_append,bill] using after
  obtain ⟨j,budget,done⟩ := run N 0 []
  rw [Nat.add_zero,List.append_nil] at done
  have rest : step e (endAt e R 0 N []) = endAt e R 0 N [] := by simp [step,endAt,idle]
  rw [← Nat.sub_add_cancel (budget.trans time),Function.iterate_add_apply,beginAt,
    done,Function.iterate_fixed rest]

end Spool
end CellularAutomata.Advice.Unary.Edges
