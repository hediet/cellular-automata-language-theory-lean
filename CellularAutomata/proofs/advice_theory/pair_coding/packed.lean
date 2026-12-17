import CellularAutomata.proofs.advice_theory.pair_coding.words

/-!
# An opaque two-by-two simulation

Registers 0 and 1 are the two cells at time `2*t`. At the next
generation, registers 2 and 3 give the left cell at times `2*t` and
`2*t+1`. A bit from the last pair chooses the exact endpoint phase.
-/

namespace CellularAutomata.PairCoding

open CellAutomaton UniformLocal Separation.Blocks

variable {α β γ : Type}

def Aligned (lo hi : α → Option β) (x : Word α) (y : Word β) :=
  ∀ p : ℤ, (word_to_config x p).bind lo = word_to_config y (2*p) ∧
    (word_to_config x p).bind hi = word_to_config y (2*p+1)

def packed (lo hi : α → Option β) (odd : Option α → Bool) (γ : Type) :
    Program (Option α) (Option β) γ :=
  .localRule {
    Control := Bool × Bool
    registers := 4
    initialControl a := (odd a,false)
    initialState i := .embed (.read fun a => a.bind (if i.val = 1 then hi else lo))
    nextControl := .read fun f => ((f 2).1,(f 1).1)
    nextState i :=
      let l := .transition (.register (0,0)) (.register (0,1)) (.register (1,0))
      let a := .transition (.register (0,1)) (.register (1,0)) (.register (1,1))
      let b := .transition (.register (1,0)) (.register (1,1)) (.register (2,0))
      let r := .transition (.register (1,1)) (.register (2,0)) (.register (2,1))
      if i.val = 0 then .transition l a b else
      if i.val = 1 then .transition a b r else
      if i.val = 2 then .register (1,0) else a
    project := .project (.branch (.read Prod.snd) (.register 2) (.register 3))
  }

variable {lo hi : α → Option β} {x : Word α} {y : Word β}
  (h : Aligned lo hi x y) (odd : Option α → Bool) (C : CArtTransducer β γ)

include h in
theorem packed_run (t : ℕ) (p : ℤ) :
    let cell := ((packed lo hi odd γ).compile C).nextt x t p
    cell.2 0 = C.nextt y (2*t) (2*p) ∧ cell.2 1 = C.nextt y (2*t) (2*p+1) ∧
    cell.1.1 = odd (word_to_config x (p+t)) := by
  induction t generalizing p with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    exact ⟨congrArg C.embed (h p).1,congrArg C.embed (h p).2,rfl⟩
  | succ t ih =>
    let row := fun p => ((packed lo hi odd γ).compile C).nextt x t p
    let l := C.δ ((row (p-1)).2 0) ((row (p-1)).2 1) ((row p).2 0)
    let a := C.δ ((row (p-1)).2 1) ((row p).2 0) ((row p).2 1)
    let b := C.δ ((row p).2 0) ((row p).2 1) ((row (p+1)).2 0)
    let r := C.δ ((row p).2 1) ((row (p+1)).2 0) ((row (p+1)).2 1)
    rw [nextt_succ,next_apply]
    change C.δ l a b = _ ∧ C.δ a b r = _ ∧ (row (p+1)).1.1 = _
    dsimp only [l,a,b,r,row]
    rw [(ih (p-1)).1,(ih (p-1)).2.1,(ih p).1,(ih p).2.1,(ih (p+1)).1,
      (ih (p+1)).2.1,(ih (p+1)).2.2,show 2*(t+1) = 2*t+1+1 by omega]
    simp only [nextt_succ,next_apply,show 2*(p-1) = 2*p-1-1 by omega,
      show 2*(p+1) = 2*p+1+1 by omega,sub_add_cancel,add_sub_cancel_right,
      show p+↑(t+1 : ℕ) = p+1+t by omega,and_self]

include h in
theorem packed_previous (t : ℕ) (p : ℤ) :
    let cell := ((packed lo hi odd γ).compile C).nextt x (t+1) p
    cell.2 2 = C.nextt y (2*t) (2*p) ∧ cell.2 3 = C.nextt y (2*t+1) (2*p) ∧
    cell.1.2 = odd (word_to_config x (p+t)) := by
  let row := fun p => ((packed lo hi odd γ).compile C).nextt x t p
  rw [nextt_succ,next_apply]
  refine ⟨(packed_run h odd C t p).1,?_,(packed_run h odd C t p).2.2⟩
  change C.δ ((row (p-1)).2 1) ((row p).2 0) ((row p).2 1) = _
  dsimp only [row]
  rw [(packed_run h odd C t (p-1)).2.1,(packed_run h odd C t p).1,
    (packed_run h odd C t p).2.1,nextt_succ C,next_apply,
    show 2*(p-1)+1 = 2*p-1 by omega]

include h in
theorem packed_trace (t : ℕ) :
    ((packed lo hi odd γ).compile C).trace x (t+1) =
      C.trace y (if odd (word_to_config x t) then 2*t else 2*t+1) := by
  let cell := ((packed lo hi odd γ).compile C).nextt x (t+1) 0
  change C.project (if cell.1.2 then cell.2 2 else cell.2 3) = _
  obtain ⟨one,two,test⟩ := packed_previous h odd C t 0
  dsimp only [cell]
  rw [test,one,two,zero_add,mul_zero]
  split <;> rfl

theorem aligned_expand (w : Word (β × β)) :
    Aligned (some ∘ Prod.fst) (some ∘ Prod.snd) w (expand w) := by
  intro p
  rw [(pair w p).1,(pair w p).2]
  cases word_to_config w p <;> exact ⟨rfl,rfl⟩

/-- The same simulation exposes either a spatial pair or a temporal pair
to a finite producer. -/
def sample (C : CArtTransducer β γ) (i j : Fin 4) : CArtTransducer (β × β) (γ × γ) :=
  let T := (packed (some ∘ Prod.fst) (some ∘ Prod.snd) (fun _ => false) γ).compile C
  { Q := T.Q, embed := T.embed, δ := T.δ
    project := fun s => (C.project (s.2 i),C.project (s.2 j)) }

theorem space (C : CArtTransducer β γ) (w : Word (β × β)) (t : ℕ) (p : ℤ) :
    (sample C 0 1).comp w t p =
      (C.comp (expand w) (2*t) (2*p),C.comp (expand w) (2*t) (2*p+1)) := by
  obtain ⟨left,right,_⟩ := packed_run (aligned_expand w) (fun _ => false) C t p
  exact Prod.ext (congrArg C.project left) (congrArg C.project right)

theorem time (C : CArtTransducer β γ) (w : Word (β × β)) (t : ℕ) :
    (sample C 2 3).trace w (t+1) =
      (C.trace (expand w) (2*t),C.trace (expand w) (2*t+1)) := by
  obtain ⟨left,right,_⟩ := packed_previous (aligned_expand w) (fun _ => false) C t 0
  rw [mul_zero] at left right
  exact Prod.ext (congrArg C.project left) (congrArg C.project right)

end CellularAutomata.PairCoding
