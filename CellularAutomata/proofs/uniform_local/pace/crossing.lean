import CellularAutomata.proofs.uniform_local.pace.pins
import CellularAutomata.proofs.uniform_local.pace.mesh

/-!
# A right edge crosses a fixed rational ray

The incoming diagonal can change by a linear amount. But it never
increases, and the two pins leave much less freedom than the number
of ticks for which we can keep following the right edge. Round the
*slope*, not the deadline: the crossing is read on its own input prefix.
-/

namespace CellularAutomata.UniformLocal.Pace.Mesh

open Visibility Pins
open UnitRate (seat delta seated)

variable {α β : Type} {D R L k a g t h n H : ℕ} {p : ℤ}

private def col (t : ℕ) (p : ℤ) := ((t:ℤ)+p).toNat

private theorem direction (size : n ≤ L*R) (inside : t < n)
    (time : n+2*R ≤ 2*t) :
    ∃ k : Ray L, 0 < k.val ∧ L*(n-t) ≤ k.val*n ∧ k.val*n ≤ L*(n-t+R) := by
  let b := L*(n-t)/n+1
  have low : L*(n-t) ≤ b*n := by
    have := Nat.div_add_mod (L*(n-t)) n
    have := Nat.mod_lt (L*(n-t)) (by omega : 0 < n)
    rw [mul_comm b,show n*b = n*(L*(n-t)/n)+n by rw [Nat.mul_succ]]
    omega
  have high : b*n ≤ L*(n-t+R) := by
    unfold b
    rw [Nat.succ_mul,Nat.mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) size
  have half : 2*b ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    rw [Nat.mul_assoc]
    apply (Nat.mul_le_mul_left 2 high).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨⟨b,by omega⟩,Nat.succ_pos _,low,high⟩

private theorem aim {x : ℕ} (le : k ≤ L) (pos : 0 < L)
    (lo : k*x ≤ L*p.toNat) (hi : L*p.toNat ≤ k*x+3*L) (nonneg : 0 ≤ p) :
    ↑(k*(x/L)) ≤ p ∧ p ≤ ↑(k*(x/L)) + (↑L:ℤ) + 3 := by
  have main : L*(k*(x/L)) = k*(L*(x/L)) := Nat.mul_left_comm ..
  have lower : k*(x/L) ≤ p.toNat := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [main]
    exact (Nat.mul_le_mul_left _ (Nat.mul_div_le x L)).trans lo
  have upper : p.toNat ≤ k*(x/L)+L+3 := by
    have wide : k*x ≤ k*(L*(x/L))+L*L := by
      calc
        _ = k*(L*(x/L)+x%L) := by rw [Nat.div_add_mod]
        _ ≤ _ := by rw [Nat.mul_add];exact Nat.add_le_add_left (Nat.mul_le_mul le
          (Nat.mod_lt x pos).le) _
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add,Nat.mul_add,main]
    omega
  omega

private theorem reach {T : Machine α β} {w : Word α} {z : Pair g} {i : T.Slot}
    {v : Word (Output α β)} (pin : ¬Bad T w a R z)
    (ok : Compatible w a z v) (long : w.length ≤ v.length+R) (short : v.length ≤ w.length+R)
    (left : g ≤ R) (right : w.length ≤ a+5*R)
    (inside : t+p.natAbs < w.length) (tall : 4*w.length ≤ 5*h)
    (hit : Holds T (paint w a z) t p i h v) :
    w.length ≤ col t p + 6*R ∧ p ≤ (t:ℤ)+R := by
  have see (b : Bool) : ¬hidden a g t p b :=
    fun miss => pin ⟨t,p,i,h,v,b,inside,miss,tall,long,short,ok,hit⟩
  have l := see true
  have r := see false
  simp only [Pins.hidden,ite_true,Bool.false_eq_true,ite_false,col] at l r ⊢
  omega

variable [Alphabet α] [Alphabet β] {T : Machine α β} {w : Word α}
    {z : Pair g} {i : T.Slot} {v : Word (Output α β)}

private theorem walk (cost : Bounds T D) (pin : ¬Bad T w a R z)
    (ok : Compatible w a z v) (long : w.length ≤ v.length+R) (short : v.length ≤ w.length+R)
    (left : g ≤ R) (right : w.length ≤ a+5*R) (room : 32*R < w.length)
    (ray : Ray L) (pos : 0 < ray.val)
    (finish : ℕ) (enough : ray.val*w.length ≤ L*(w.length-finish-6*R))
    (le : finish ≤ t) (inside : t+p.natAbs < w.length)
    (target : 4*w.length ≤ 5*H) (tall : H + D*(t-finish) ≤ h)
    (below : L*p.toNat ≤ ray.val*col t p + 3*L)
    (hit : Holds T (paint w a z) t p i h v) :
    ∃ s q j e, s + Int.natAbs q < w.length ∧ w.length ≤ col s q + 6*R ∧
      0 ≤ q ∧ ray.val*col s q ≤ L*q.toNat ∧ L*q.toNat ≤ ray.val*col s q+3*L ∧
      H ≤ e ∧ Holds T (paint w a z) s q j e v := by
  induction t,le using Nat.le_induction generalizing p i h with
  | base =>
    have low := (reach pin ok long short left right inside (by omega) hit).1
    have good : ray.val*col finish p ≤ L*p.toNat := by
      apply (Nat.mul_le_mul_left ray.val (show col finish p ≤ w.length by unfold col;omega)).trans
      exact enough.trans (Nat.mul_le_mul_left _ (by unfold col at low;omega))
    have := Nat.mul_pos pos (show 0 < col finish p by omega)
    have nonneg : 0 ≤ p := by
      by_contra! neg
      rw [Int.toNat_of_nonpos neg.le,Nat.mul_zero] at good
      omega
    exact ⟨_,_,_,_,inside,low,nonneg,good,below,by omega,hit⟩
  | succ t le ih =>
    have low := (reach pin ok long short left right inside (by omega) hit).1
    by_cases good : ray.val*col (t+1) p ≤ L*p.toNat
    · have := Nat.mul_pos pos (show 0 < col (t+1) p by omega)
      have positive : 0 ≤ p := by
        by_contra! neg
        rw [Int.toNat_of_nonpos neg.le,Nat.mul_zero] at good
        omega
      exact ⟨_,_,_,_,inside,low,positive,good,below,by omega,hit⟩
    rw [Nat.succ_sub le,Nat.mul_succ] at tall
    obtain ⟨j,d,small,prev,_⟩ := descend cost hit (by omega) false
    have step := UnitRate.bounds j.1
    refine ih (by omega) (by omega) ?_ prev
    have before : col (t+1) p ≤ col t (p+Motion.move j.1)+2 := by unfold col;omega
    have old := Nat.mul_le_mul_left ray.val before
    rw [Nat.mul_add] at old
    have inc := Nat.mul_le_mul_left L (show (p+Motion.move j.1).toNat ≤ p.toNat+1 by omega)
    rw [Nat.mul_succ] at inc
    omega

theorem cross (cost : Bounds T D) (pin : ¬Bad T w a R z)
    (ok : Compatible w a z v) (long : w.length ≤ v.length+R) (short : v.length ≤ w.length+R)
    (left : g ≤ R) (right : w.length ≤ a+5*R)
    (pos : 0 < R) (room : 32*R < w.length)
    (size : w.length ≤ L*R) (inside : t+p.natAbs < w.length)
    (target : 4*w.length ≤ 5*H) (tall : H + D*(32*R) ≤ h)
    (hit : Holds T (paint w a z) t p i h v) :
    ∃ x < w.length, w.length ≤ x+6*R ∧
      ∃ (site : Site L (L+3)) (s : ℕ) (j : T.Slot) (e : ℕ), (s:ℤ)+Mesh.pos (x/L) site = x ∧
        H ≤ e ∧ Holds T (paint w a z) s (Mesh.pos (x/L) site) j e v := by
  obtain ⟨s,q,j,e,eq,lo,hi,depth,_,endAt⟩ := descend_right cost hit (32*R) (by omega)
  have wide := reach pin ok long short left right (by omega) (by omega) endAt
  unfold col at wide
  obtain ⟨ray,positive,lower,upper⟩ := direction size (by omega : t < w.length) (by omega)
  have start : L*p.toNat ≤ ray.val*col t p + 3*L := by
    by_cases neg : p < 0
    · simp [Int.toNat_of_nonpos neg.le]
    have eq : w.length-t = p.toNat+(w.length-col t p) := by unfold col;omega
    rw [eq,Nat.mul_add] at lower
    have add : ray.val*col t p + ray.val*(w.length-col t p) = ray.val*w.length := by
      rw [← Nat.mul_add,Nat.add_sub_of_le (by unfold col;omega)]
    have := Nat.mul_le_mul_right (w.length-col t p) (show ray.val ≤ L by omega)
    omega
  have enough := upper.trans (Nat.mul_le_mul_left L
    (show w.length-t+R ≤ w.length-s-6*R by omega))
  obtain ⟨u,l,r,f,within,seen,nonneg,le,ge,high,found⟩ :=
    walk cost pin ok long short left right room ray positive s enough (by omega) inside target
      (by rw [show t-s = 32*R by omega];exact tall) start hit
  let x := col u l
  have bound := aim (show ray.val ≤ L by omega) (by omega) le ge nonneg
  let site : Site L (L+3) := (ray,seat (L+3) (l-↑(ray.val*(x/L))))
  have spot : Mesh.pos (x/L) site = l := by
    change ↑(ray.val*(x/L)) + delta (seat _ _) = l
    rw [seated (by unfold x;omega)]
    omega
  refine ⟨x,by unfold x col;omega,seen,site,u,r,f,?_,high,?_⟩
  · rw [spot];unfold x col;omega
  · rwa [spot]

end CellularAutomata.UniformLocal.Pace.Mesh
