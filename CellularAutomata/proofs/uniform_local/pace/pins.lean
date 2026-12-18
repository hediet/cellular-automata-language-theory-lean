import CellularAutomata.proofs.uniform_local.pace.visibility

/-!
# Two finite colour blocks pin a whole family of prefixes

Instead of counting a single right edge, charge a rectangle. First trim
to disjoint length bands by left descent, then spend a linear number of
ticks on each right edge. All these registers still know both colours.
If the original site missed a block, every charged register misses it too.
There is no union bound over continuations, payloads, or observation times.
-/

namespace CellularAutomata.UniformLocal.Pace

open UnitRate (bounds local_run)
open Visibility

variable {σ γ α β : Type} {D t h n m g a : ℕ} {p : ℤ}

theorem trim [Alphabet σ] [Alphabet γ] {T : Table (Option σ) (Option γ)}
    {w : Word σ} {i : T.Slot} {v : Word γ}
    (cost : Bounds T D) (top : Holds T w t p i h v)
    (r : ℕ) (le : r ≤ v.length) (room : v.length ≤ r+2*h) :
    ∃ s q j e u, s ≤ t ∧ p-(t-s:ℕ) ≤ q ∧ q ≤ p+(t-s:ℕ) ∧
      r ≤ u.length ∧ u.length ≤ r+2*D ∧ u <+: v ∧
      v.length+2*e = u.length+2*h ∧ Holds T w s q j e u := by
  induction t generalizing p i h v with
  | zero =>
    have := initial cost top
    exact ⟨0,p,i,h,v,le_rfl,by simp,by simp,le,by omega,List.prefix_rfl,rfl,top⟩
  | succ t ih =>
    by_cases short : v.length ≤ r+2*D
    · exact ⟨t+1,p,i,h,v,le_rfl,by simp,by simp,le,short,List.prefix_rfl,rfl,top⟩
    obtain ⟨k,d,small,prev,_⟩ := descend cost top (by omega) true
    simp only [ite_true] at prev
    have len : (v.take (v.length-2*d)).length = v.length-2*d := by simp
    obtain ⟨s,q,j,e,u,early,lo,hi,left,right,sub,depth,hit⟩ := ih prev (by omega) (by omega)
    have := bounds k.1
    exact ⟨s,q,j,e,u,by omega,by omega,by omega,left,right,sub.trans (List.take_prefix ..),
      by omega,hit⟩

namespace Pins

abbrev Ink (g : ℕ) := Fin g → Bool
abbrev Pair (g : ℕ) := Ink g × Ink g

def tone (x : Ink g) (j : ℕ) := if h : j < g then x ⟨j,h⟩ else false

def paint (w : Word α) (a : ℕ) (z : Pair g) : Word (Input α) :=
  List.ofFn fun i : Fin w.length =>
    (w[i],if i.val < g then tone z.1 i.val else if i.val < a then tone z.2 (a-1-i.val) else false)

@[simp] theorem length_paint (w : Word α) (a : ℕ) (z : Pair g) :
    (paint w a z).length = w.length := List.length_ofFn

@[simp] theorem erase (w : Word α) (a : ℕ) (z : Pair g) :
    (paint w a z).map Prod.fst = w := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [paint]

private theorem identify (w : Word α) (apart : 2*g ≤ a) (within : a ≤ w.length)
    {x y : Pair g} (eq : (paint w a x).take a = (paint w a y).take a) : x = y := by
  have same (k : ℕ) (hk : k < a) :
      (paint w a x)[k]'(by simp;omega) = (paint w a y)[k]'(by simp;omega) := by
    have := congrArg (fun v => v[k]?) eq
    simpa only [List.getElem?_take,ite_eq_left hk,Option.some.injEq,List.getElem?_eq_getElem
      (show k < (paint w a x).length by simp;omega),List.getElem?_eq_getElem
      (show k < (paint w a y).length by simp;omega)] using this
  apply Prod.ext <;> funext i
  · simpa [paint,tone,i.isLt] using same i.val (by omega)
  · simpa [paint,tone,show ¬a-1-i.val < g by omega,show a-1-i.val < a by omega,
      show a-1-(a-1-i.val) = i.val by omega,i.isLt] using same (a-1-i.val) (by omega)

def hidden (a g t : ℕ) (p : ℤ) (b : Bool) : Prop :=
  if b then (g:ℤ)+t ≤ p else (t:ℤ)+p+g < a

private theorem earlier {b : Bool} {s : ℕ} {q : ℤ} (miss : hidden a g t p b)
    (le : s ≤ t) (lo : p-(t-s:ℕ) ≤ q) (hi : q ≤ p+(t-s:ℕ)) : hidden a g s q b := by
  cases b <;> simp only [hidden,ite_true,Bool.false_eq_true,ite_false] at miss ⊢ <;> omega

private theorem invisible (T : Machine α β) (w : Word α) {x y : Pair g} {b : Bool}
    (miss : hidden a g t p b)
    (eq : (if b then x.2 else x.1) = (if b then y.2 else y.1)) :
    T.run (paint w a x) t p = T.run (paint w a y) t p := by
  apply local_run
  intro i lo hi
  rw [word_to_config_apply,word_to_config_apply]
  simp only [length_paint]
  split
  · cases b <;> simp only [hidden,ite_true,Bool.false_eq_true,ite_false] at eq miss
    · simp only [paint,List.getElem_ofFn,eq,tone]
      split_ifs <;> first | rfl | omega
    · simp [paint,eq,show ¬(p-t+i).toNat < g by omega]
  · rfl

variable (T : Machine α β) (w : Word α)

def Compatible (a : ℕ) (z : Pair g) (v : Word (Output α β)) :=
  (v.map Prod.fst).take a = (paint w a z).take a

def Bad (a R : ℕ) (z : Pair g) :=
  ∃ t p i h v b, t + Int.natAbs p < w.length ∧ hidden a g t p b ∧
    4*w.length ≤ 5*h ∧ w.length ≤ v.length+R ∧ v.length ≤ w.length+R ∧
    Compatible w a z v ∧ Holds T (paint w a z) t p i h v

variable [Alphabet α] [Alphabet β]

private theorem charges {z : Pair g} {R : ℕ} (cost : Bounds T D)
    (scale : R = (2*D+1)*m) (room : 32*R ≤ w.length) (edge : a+2*R ≤ w.length)
    (bad : Bad T w a R z) :
    ∃ b, ∀ k : Fin m, ∃ r t, w.length-R = r + (2*D+1)*(k.val+1) ∧
      ∀ d : Fin m, ∃ s p i, s+d.val = t ∧ s + Int.natAbs p < w.length ∧ hidden a g s p b ∧
        let v := contents T (paint w a z) s p i
        r ≤ v.length ∧ v.length ≤ r+2*D ∧ Compatible w a z v := by
  obtain ⟨t,p,i,h,v,b,inside,miss,tall,long,short,ok,top⟩ := bad
  refine ⟨b,fun k => ?_⟩
  let r := w.length-R-(2*D+1)*(k.val+1)
  have le := Nat.mul_le_mul_left (2*D+1) k.isLt
  rw [← scale,Nat.mul_succ] at le
  have bands : w.length-R = r + (2*D+1)*(k.val+1) := by unfold r;rw [Nat.mul_succ];omega
  rw [Nat.mul_succ] at bands
  obtain ⟨u,q,j,e,y,early,lo,hi,low,high,sub,depth,hit⟩ := trim cost top r (by omega) (by omega)
  have next := earlier miss early lo hi
  refine ⟨r,u,by rw [Nat.mul_succ];exact bands,fun d => ?_⟩
  have small : D*d.val ≤ R :=
    (Nat.mul_le_mul (by omega : D ≤ 2*D+1) d.isLt.le).trans_eq scale.symm
  obtain ⟨s,l,j',f,eq,left,right,height,_,found⟩ := descend_right cost hit d (by omega)
  refine ⟨s,l,j',eq,by omega,earlier next (by omega) (by omega) (by omega),?_⟩
  dsimp only [contents]
  rw [found,tip_payload _ _ (by omega)]
  refine ⟨low,high,?_⟩
  obtain ⟨suffix,rfl⟩ := sub
  simpa only [Compatible,List.map_append,List.take_append_of_le_length
    (show a ≤ (y.map Prod.fst).length by simp;omega)] using ok

theorem choose {R B : ℕ} (cost : Bounds T D)
    (scale : R = (2*D+1)*m) (room : 32*R ≤ w.length) (edge : a+2*R ≤ w.length)
    (apart : 2*g ≤ a) (pos : 0 < m) (size : w.length ≤ B*m)
    (many : 6*B*B*Fintype.card T.Slot < 2^g) :
    ∃ z : Pair g, ¬Bad T w a R z := by
  classical
  by_contra! bad
  choose b data using fun z : Pair g => charges T w cost scale room edge (bad z)
  choose r t bands read using fun u : Pair g × Fin m => data u.1 u.2
  choose s p i tick inside miss found using fun u : (Pair g × Fin m) × Fin m => read u.1 u.2
  let n := w.length
  let code (u : (Pair g × Fin m) × Fin m) :
      Fin n × Fin (2*n+1) × T.Slot × Bool × Ink g :=
    (⟨s u,by have := inside u;unfold n;omega⟩,
      ⟨(p u+n).toNat,by have := inside u;unfold n;omega⟩,i u,b u.1.1,
      if b u.1.1 then u.1.1.2 else u.1.1.1)
  have inject : Function.Injective code := by
    intro u v eq
    simp only [code,Prod.mk.injEq,Fin.mk.injEq] at eq
    obtain ⟨time,place,slot,side,color⟩ := eq
    have atU := inside u
    have atV := inside v
    have same : p u = p v := by unfold n at place;omega
    rw [side] at color
    have identical : contents T (paint w a u.1.1) (s u) (p u) (i u) =
        contents T (paint w a v.1.1) (s v) (p v) (i v) := by
      unfold contents
      rw [time,same,slot,invisible T w (miss v) color]
    obtain ⟨lu,hu,cu⟩ := found u
    obtain ⟨lv,hv,cv⟩ := found v
    rw [identical] at lu hu cu
    have pair := identify w apart (by omega) (cu.symm.trans cv)
    have first : u.1 = v.1 := by
      apply Prod.ext pair
      apply Fin.ext
      have one := bands u.1
      have two := bands v.1
      rw [Nat.mul_succ] at one two
      rcases lt_trichotomy u.1.2.val v.1.2.val with lt|equal|lt
      · have := Nat.mul_le_mul_left (2*D+1) lt
        rw [Nat.mul_succ] at this
        omega
      · exact equal
      · have := Nat.mul_le_mul_left (2*D+1) lt
        rw [Nat.mul_succ] at this
        omega
    have endAt := tick u
    rw [first] at endAt
    have := tick v
    exact Prod.ext first (Fin.ext (by omega))
  have card := Fintype.card_le_of_injective code inject
  simp only [Pair,Ink,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at card
  have positive := Nat.le_mul_of_pos_left m (show 0 < 2*D+1 by omega)
  apply card.not_gt
  calc
    _ ≤ B*m * (3*(B*m) * (Fintype.card T.Slot * (2 * 2^g))) :=
      Nat.mul_le_mul size (Nat.mul_le_mul_right _ (by unfold n;omega))
    _ = 6*B*B*Fintype.card T.Slot * (2^g*m*m) := by ring
    _ < 2^g * (2^g*m*m) := Nat.mul_lt_mul_of_pos_right many (by positivity)
    _ = _ := by ring

end Pins
end CellularAutomata.UniformLocal.Pace
