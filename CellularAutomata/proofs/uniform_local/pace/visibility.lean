import CellularAutomata.proofs.uniform_local.pace.edges
import CellularAutomata.proofs.uniform_local.fan

/-!
# Most retained bit tracks pin every high copy of the word

If a register sees too little of the input at either end, charge its
label string to the visible suffix or prefix. The length of that string
also tells us *where* the window is. One high copy forces many charges
at different times: the right child still has the very same payload,
and going backwards cannot enlarge the input window.
-/

namespace CellularAutomata.UniformLocal.Pace

open UnitRate (bounds local_run)
open LabelTree

variable {σ γ α β : Type} {D t h : ℕ} {p : ℤ}

theorem descend_right [Alphabet σ] [Alphabet γ] {U : Table (Option σ) (Option γ)}
    {w : Word σ} {v : Word γ}
    {i : U.Slot} (cost : Bounds U D) (hit : Holds U w t p i h v)
    (d : ℕ) (tall : D*d < h) :
    ∃ s q j e, s+d = t ∧ p-d ≤ q ∧ q ≤ p+d ∧ h ≤ e+D*d ∧ e ≤ h ∧ Holds U w s q j e v := by
  induction d generalizing t p i h with
  | zero => exact ⟨t,p,i,h,by simp,by simp,by simp,by simp,le_rfl,hit⟩
  | succ d ih =>
    rw [Nat.mul_succ] at tall ⊢
    cases t with
    | zero => have := initial cost hit;omega
    | succ t =>
      obtain ⟨j,k,le,prev,_⟩ := descend cost hit (by omega) false
      obtain ⟨s,q,r,e,eq,lo,hi,depth,upper,atSite⟩ := ih prev (by omega)
      have := bounds j.1
      exact ⟨s,q,r,e,by omega,by omega,by omega,by omega,by omega,atSite⟩

namespace Visibility

abbrev Input (α : Type) := α × Bool
abbrev Output (α β : Type) := Input α × β
abbrev Machine (α β : Type) := Table (Option (Input α)) (Option (Output α β))

def word (A : Advice α β) (w : Word α) (x : Word Bool) := (w ⨂ x) ⨂ A w

theorem length_word (A : Advice α β) (w : Word α) {x : Word Bool}
    (len : x.length = w.length) : (word A w x).length = w.length := by simp [word,len]

theorem labels_word (A : Advice α β) (w : Word α) {x : Word Bool}
    (len : x.length = w.length) :
    ((word A w x).map Prod.fst).map Prod.snd = x := by
  rw [word,List.map_fst_zip (by simp [len]),List.map_snd_zip len.le]

theorem advice_word (A : Advice α β) (w : Word α) {x : Word Bool}
    (len : x.length = w.length) : (word A w x).map Prod.snd = A w :=
  List.map_snd_zip (by simp [len])

def blind (n g t : ℕ) (p : ℤ) :=
  (t:ℤ)+p+1+g ≤ n ∨ (t:ℤ)+g ≤ p

private def piece (x : Word Bool) (t : ℕ) (p : ℤ) (left : Bool) :=
  if left then x.drop (p-t).toNat else x.take ((t:ℤ)+p+1).toNat

private theorem small {n g : ℕ} {x : Word Bool} (len : x.length = n)
    (miss : blind n g t p) : ∃ b, (b = true → t ≤ p) ∧ (piece x t p b).length ≤ n-g := by
  rcases miss with last|first
  · exact ⟨false,by simp,by simp [piece,len];omega⟩
  · exact ⟨true,by omega,by simp [piece,len];omega⟩

private theorem same_piece (U : Machine α β) (w : Word α) {x y : Word Bool}
    (lx : x.length = w.length) (ly : y.length = w.length) {q : ℤ}
    (ip : t+p.natAbs < w.length) (iq : t+q.natAbs < w.length) {b : Bool}
    (lp : b = true → t ≤ p) (lq : b = true → t ≤ q)
    (eq : piece x t p b = piece y t q b) :
    U.run (w ⨂ x) t p = U.run (w ⨂ y) t q := by
  have loc := congrArg List.length eq
  have pos : p = q ∨ (p+t < 0 ∧ q+t < 0) := by
    cases b <;> simp only [piece,ite_true,Bool.false_eq_true,ite_false,true_implies,
      List.length_take,List.length_drop,lx,ly] at loc lp lq <;> omega
  apply local_run
  intro j lo hi
  rw [word_to_config_apply,word_to_config_apply]
  rcases pos with rfl|neg
  · have size : (w ⨂ x).length = (w ⨂ y).length := by simp [lx,ly]
    split_ifs with a c
    · rw [List.getElem_zip,List.getElem_zip]
      congr 2
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem]
      cases b
      · have see := congrArg (fun v => v[(p-t+j).toNat]?) eq
        simpa only [piece,Bool.false_eq_true,ite_false,List.getElem?_take,
          ite_eq_left (show (p-t+j).toNat < ((t:ℤ)+p+1).toNat by omega)] using see
      · have see := congrArg (fun v => v[(p-t+j).toNat-(p-t).toNat]?) eq
        simpa only [piece,ite_true,List.getElem?_drop,
          Nat.add_sub_of_le (show (p-t).toNat ≤ (p-t+j).toNat by omega)] using see
    · omega
    · omega
    · rfl
  · rw [dite_eq_right (by omega),dite_eq_right (by omega)]

variable (U : Machine α β) (A : Advice α β) (w : Word α)

def Miss (g D m : ℕ) (x : Word Bool) :=
  ∃ t p i h, t + Int.natAbs p < w.length ∧ blind w.length g t p ∧
    w.length ≤ h + 2*(D*m) + 1 ∧ Holds U (w ⨂ x) t p i h (word A w x)

private def strings (n : ℕ) := (Finset.range (n+1)).biUnion labels

private theorem strings_size (n : ℕ) : (strings n).card ≤ 2^(n+1) := by
  apply Finset.card_biUnion_le.trans
  simp only [labels_size,Nat.geomSum_eq (by decide : 2 ≤ 2),Nat.reduceSub,Nat.div_one]
  exact Nat.sub_le _ _

variable [Alphabet α] [Alphabet β]

private theorem charges {g m : ℕ} (cost : Bounds U D) (space : 8*(D*m)+2 ≤ w.length)
    {x : Word Bool} (len : x.length = w.length) (bad : Miss U A w g D m x) :
    ∃ t, ∀ d : Fin m, ∃ s p j b, s+d.val = t ∧ s + Int.natAbs p < w.length ∧ (b = true → s ≤ p) ∧
      piece x s p b ∈ strings (w.length-g) ∧
      ((U.run (w ⨂ x) s p).2 j).close.payload = word A w x := by
  obtain ⟨t,p,i,h,inside,miss,tall,hit⟩ := bad
  refine ⟨t,fun d => ?_⟩
  have room := Nat.mul_le_mul_left D d.isLt.le
  obtain ⟨s,q,j,e,eq,lo,hi,depth,_,atSite⟩ := descend_right cost hit d (by omega)
  obtain ⟨b,side,size⟩ := small (t := s) (p := q) (g := g) len (by unfold blind at *;omega)
  refine ⟨s,q,j,b,eq,by omega,side,Finset.mem_biUnion.mpr
    ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le size),mem_labels.mpr rfl⟩,?_⟩
  rw [atSite,tip_payload _ _ (by rw [length_word A w len];omega)]

theorem count {g m : ℕ} (cost : Bounds U D) (space : 8*(D*m)+2 ≤ w.length)
    (bad : Finset (Word Bool)) (valid : ∀ x ∈ bad, x.length = w.length ∧ Miss U A w g D m x) :
    bad.card*m ≤ w.length * (Fintype.card U.Slot * (2 * 2^(w.length-g+1))) := by
  choose t all using fun x : ↥bad =>
    charges U A w cost space (valid x x.property).1 (valid x x.property).2
  choose s p j b eq inside left short read using fun z : ↥bad × Fin m => all z.1 z.2
  let code (z : ↥bad × Fin m) :
      Fin w.length × U.Slot × Bool × ↥(strings (w.length-g)) :=
    (⟨s z,by have := inside z;omega⟩,j z,b z,⟨_,short z⟩)
  have inj : Function.Injective code := by
    intro z u same
    simp only [code,Prod.mk.injEq,Fin.mk.injEq,Subtype.mk.injEq] at same
    obtain ⟨time,slot,side,view⟩ := same
    have lz := (valid _ z.1.property).1
    have lu := (valid _ u.1.property).1
    have one := read z
    rw [time,side] at view
    have sz := left z
    rw [time,side] at sz
    rw [time,slot,same_piece U w lz lu (time ▸ inside z) (inside u) sz (left u) view,read u] at one
    have first : z.1 = u.1 := Subtype.ext ((labels_word A w lz).symm.trans
      ((congrArg (fun v => (v.map Prod.fst).map Prod.snd) one.symm).trans (labels_word A w lu)))
    have endAt := eq z
    rw [first] at endAt
    have := eq u
    exact Prod.ext first (Fin.ext (by omega))
  have size := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe] at size
  exact size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (strings_size _))))

end Visibility
end CellularAutomata.UniformLocal.Pace
