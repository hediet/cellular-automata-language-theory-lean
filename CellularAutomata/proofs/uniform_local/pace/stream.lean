import CellularAutomata.proofs.uniform_local.pace.crossing
import CellularAutomata.proofs.uniform_local.pace.paint
import CellularAutomata.proofs.uniform_local.pace.prefix_reader
import CellularAutomata.proofs.uniform_local.pace.retime
import CellularAutomata.proofs.uniform_local.pace.stem

/-!
# Simultaneous exact prefix predictions

Run a fixed finite bank on the unmarked input. For every cut `p | s`
it has already produced the exact consumer computation for **each**
prefix length `r` in a band near `|p|`, up to `|p| - C*|s|`. The
observation can be made as late as any prescribed fixed fraction of
`|p|`. The entry and tick may depend on the continuation, but not on the
consumer. No selector or compatibility of successive entries is assumed.
-/

namespace CellularAutomata.UniformLocal.Pace

open Visibility Pins

variable {α β I : Type}

def Streams (A : Advice α β) (rate C : ℕ) (F : I → Table (Option α) (Option (α × β))) :=
  ∀ (p s : Word α) (r : ℕ), 0 < r → C*(p.length-r) ≤ p.length → r+C*s.length ≤ p.length →
    ∃ x < p.length, rate*(p.length-(x+1)) ≤ p.length ∧
      ∃ i, endpoint (F i) (p.take (x+1)) = root ((A.retainInput (p ++ s)).take r)

namespace Stream

private def band (b : ℕ) (large : 5 ≤ b) : Fractional.Band :=
  ⟨b-4,b-3,b,by omega,by omega⟩

private theorem scale {b g D n : ℕ} (large : 5 ≤ b)
    (long : b*(2*D+1)*(g+5) ≤ n) (starts : (band b large).grid.start ≤ n) :
    let a := (band b large).grid.selector n
    ∃ m R, R = (2*D+1)*m ∧ g+5 ≤ m ∧ b*R ≤ n ∧ n ≤ 2*b*R ∧
      a+2*R ≤ n ∧ n ≤ a+5*R := by
  intro a
  let m := n/(b*(2*D+1))
  let R := (2*D+1)*m
  have pos : 0 < b*(2*D+1) := Nat.mul_pos (by omega) (by omega)
  have big : g+5 ≤ m := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];exact long)
  have low : b*R ≤ n := by rw [← mul_assoc];exact Nat.mul_div_le ..
  have high : n ≤ b*R+b*(2*D+1) := by
    have := Nat.mod_lt n pos
    have := Nat.div_add_mod n (b*(2*D+1))
    rw [← mul_assoc]
    unfold m
    omega
  have slack : 5*(b*(2*D+1)) ≤ b*R := by
    rw [← mul_assoc b,mul_comm 5]
    exact Nat.mul_le_mul_left _ (by omega)
  have edge := (band b large).grid_contains starts
  change (b-4)*n < b*a ∧ b*a < (b-3)*n at edge
  rw [Nat.sub_mul,Nat.sub_mul] at edge
  refine ⟨m,R,rfl,big,low,by rw [mul_assoc];omega,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    rw [Nat.mul_add,Nat.mul_left_comm b 2]
    omega
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    rw [Nat.mul_add,Nat.mul_left_comm b 5]
    omega

variable [Alphabet α] [Alphabet β] {A : Advice α β} {T : Machine α β}
    {rate D g b : ℕ}

private def lift (A : Advice α β) :=
  (A.lift (Prod.fst : Input α → α)).retainInput

private theorem hit (cover : T.Covers (lift A)) (cost : Bounds T D)
    (wide : 256*(D+1)+6*rate ≤ b) (large : 5 ≤ b)
    (many : 6*(2*b*(2*D+1))*(2*b*(2*D+1))*Fintype.card T.Slot < 2^g)
    (p s : Word α) (r : ℕ) (pos : 0 < r) (near : 2*b*(p.length-r) ≤ p.length)
    (paid : r+slope T*s.length ≤ p.length)
    (long : b*(2*D+1)*(g+5) ≤ p.length) (starts : (band b large).grid.start ≤ p.length) :
    let l := (band b large).grid.selector
    ∃ (z : Pair g) (x : ℕ), x < p.length ∧ rate*(p.length-(x+1)) ≤ p.length ∧
      ∃ (site : Mesh.Site (2*b) (2*b+3)) (t : ℕ) (j : T.Slot) (e : ℕ)
        (y : Word (Output α β)) (d : ℕ),
        (t:ℤ)+Mesh.pos (x/(2*b)) site = x ∧
        Holds T (colors α l z p) t (Mesh.pos (x/(2*b)) site) j e y ∧
        d ≤ 2*D ∧ d ≤ e ∧ 2*r ≤ 3*(e-d)+2 ∧
        (y.take (y.length-d)).map eraseBit = (A.retainInput (p ++ s)).take r := by
  intro l
  let a := l p.length
  obtain ⟨m,R,eq,big,low,high,edge,right⟩ := scale large long starts
  change a+2*R ≤ p.length at edge
  change p.length ≤ a+5*R at right
  have unit : m ≤ R := eq.symm ▸ Nat.le_mul_of_pos_left _ (by omega : 0 < 2*D+1)
  have width : 2*D+1 ≤ R := eq.symm ▸ Nat.le_mul_of_pos_right _ (by omega : 0 < m)
  have room := (Nat.mul_le_mul_right R wide).trans low
  rw [Nat.add_mul,mul_assoc,add_mul,one_mul,mul_assoc] at room
  have work : D*(32*R) = 32*(D*R) := Nat.mul_left_comm ..
  have size : p.length ≤ 2*b*(2*D+1)*m := by rwa [mul_assoc _ _ m,← eq]
  have keep : p.length ≤ r+R := by
    have : p.length-r ≤ R := Nat.le_of_mul_le_mul_left (near.trans high) (by omega)
    omega
  obtain ⟨z,pin⟩ := Pins.choose T p cost eq (by omega) edge (by omega) (by omega) size many
  have fee : r+slope T*((paint (p ++ s) a z).length-(paint p a z).length) ≤ (paint p a z).length := by
    simpa using paid
  obtain ⟨u,q,i,h,y,inside,pre,len,small,tall,top⟩ :=
    on_stem T cover cost (Pins.extend p s a z) pos fee
  rw [length_paint] at inside
  have prefixEq {δ : Type} {w v : Word δ} (sub : w <+: v) (k : ℕ) (le : k ≤ w.length) :
      w.take k = v.take k := by
    obtain ⟨t,rfl⟩ := sub
    rw [List.take_append_of_le_length le]
  have ok : Compatible p a z y := by
    have sub := pre.map Prod.fst
    rw [lift,Advice.retainInput_fst] at sub
    exact (prefixEq sub a (by rw [List.length_map];omega)).trans
      (prefixEq (Pins.extend p s a z) a (by rw [length_paint];omega)).symm
  let H := h-D*(32*R)
  obtain ⟨x,lt,late,site,t,j,e,tick,enough,found⟩ :=
    Mesh.cross (H := H) cost pin ok (by omega) (by omega) (by omega) right (by omega)
      (by omega) high inside (by unfold H;omega) (by unfold H;omega) top
  have time : rate*(p.length-(x+1)) ≤ p.length := by
    apply (Nat.mul_le_mul_left rate (by omega : p.length-(x+1) ≤ 6*R)).trans
    rw [Nat.mul_left_comm]
    omega
  unfold H at enough
  refine ⟨z,x,lt,time,site,t,j,e,y,y.length-r,tick,found,by omega,by omega,by omega,?_⟩
  rw [Nat.sub_sub_self len,prefixEq pre r len,List.map_take,lift,erase_answer]

end Stream

open Pace.Stream in
theorem stream {A : Advice α β} [Alphabet α] [Alphabet β]
    (uniform : A.IsUniformlyLocallySimulatable) (rate : ℕ) :
    ∃ C > 0, ∃ (I : Type) (_ : Alphabet I) (F : I → Table (Option α) (Option (α × β))),
      Streams A rate C F := by
  classical
  obtain ⟨P,ok⟩ := uniform (Input α) Prod.fst Bool
  obtain ⟨T,cover⟩ := P.cover ok
  obtain ⟨D,cost⟩ := bounded T
  let b := 256*(D+1)+6*rate
  have large : 5 ≤ b := by unfold b;omega
  let g := 6*(2*b*(2*D+1))*(2*b*(2*D+1))*Fintype.card T.Slot
  let G := (band b large).grid
  let N := G.start + b*(2*D+1)*(g+5)
  let C := 2*b + slope T
  choose J fin B read using fun z : Pair g =>
    Mesh.readers (K := 2*b+3) T (colors α G.selector z) (colors_two (G.markerTwoStage α) z)
      eraseBit (by omega : 0 < 2*b) (2*D)
  let Short := {w : Word (α × β) // w.length ≤ N}
  let _ : Fintype Short := (List.finite_length_le _ N).fintype
  let _ : Inhabited Short := ⟨⟨[],by simp⟩⟩
  let I := Short ⊕ Σ z : Pair g, J z
  let F : I → Table (Option α) (Option (α × β)) :=
    Sum.elim (fun v => Mesh.constant α v.val) (fun v => Retime.restore (B v.1 v.2))
  refine ⟨C,by unfold C;omega,I,inferInstance,F,fun p s r pos near paid => ?_⟩
  simp only [C,add_mul] at near paid
  by_cases long : N ≤ p.length
  · obtain ⟨z,x,lt,late,site,t,j,e,y,d,tick,found,small,le,high,eq⟩ :=
      hit (T := T) (A := A) (rate := rate) (b := b) cover cost le_rfl large (Nat.lt_two_pow_self (n := g))
        p s r pos (by omega) (by omega) (by unfold N at long;omega) (by unfold N G at long;omega)
    obtain ⟨i,h⟩ := read z p x lt site t tick j e y found d small le
    rw [eq] at h
    exact ⟨x,lt,late,.inr ⟨z,i⟩,Retime.restored _ _ h (by rw [List.length_take];omega)⟩
  · let v : Short := ⟨(A.retainInput (p ++ s)).take r,by rw [List.length_take];omega⟩
    exact ⟨p.length-1,by omega,by rw [show p.length-(p.length-1+1) = 0 by omega];simp,
      .inl v,Mesh.fixed _ _⟩

end CellularAutomata.UniformLocal.Pace
