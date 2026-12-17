import CellularAutomata.proofs.uniform_local.moving.routes
import CellularAutomata.proofs.advice_theory.chunks.guesses

/-!
# Scanning the moving log

Follow all references within a frame in a single transition. A jump
of two frames leaves a skip in the finite control. The initial skip and
ticket are guesses; nothing in this scan tests that a route is genuine.
-/

namespace CellularAutomata.UniformLocal.Motion

open FiniteStateTransducer

variable {α X Γ I : Type} (C : CArtTransducer α (Bool × X)) (w : Word α)
  (g : Guide I X Γ) (k : ℕ)

abbrev Cursor (k : ℕ) (I : Type) := Option (Seat k × Ticket k I)

private def delay (n : ℕ) (z : Ticket k I) : Cursor k I :=
  some (⟨min n (k+1),by omega⟩,z)

private def chase (e : Frame k X) : ℕ → Ticket k I → Cursor k I × Word Γ
  | 0,_ => (none,[])
  | n+1,z =>
    let c := fetch g k e z
    match c.1 with
    | none => (none,c.2)
    | some (0,j) =>
      let a := chase e n j
      (a.1,a.2 ++ c.2)
    | some (d+1,j) => (delay k d j,c.2)

private def advance (s : Cursor k I) (e : Frame k X) : Cursor k I × Word Γ :=
  match s with
  | none => (none,[])
  | some (n,z) => if n.val = 0 then chase g k e (k+2) z else (delay k (n.val-1) z,[])

variable [Alphabet X]

private def play : ℕ → Cursor k I → Word Γ
  | 0,_ => []
  | n+1,s =>
    let a := advance g k s ((logCA C k).trace w n)
    play n a.1 ++ a.2

private theorem halted (n : ℕ) : play C w g k n none = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change play C w g k n none ++ [] = []
    rw [ih]
    rfl

private theorem waiting (n d : ℕ) (z : Ticket k I) (small : d ≤ k+1) :
    play C w g k (n+d) (delay k d z) = play C w g k n (delay k 0 z) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have step (e : Frame k X) :
        advance g k (delay k (d+1) z) e = (delay k d z,[]) := by
      simp [advance,delay,min_eq_left small]
    rw [Nat.add_succ,play,step]
    exact (List.append_nil _).trans (ih (by omega))

private theorem ready (n : ℕ) (z : Ticket k I) :
    play C w g k (n+1) (delay k 0 z) =
      let a := chase g k ((logCA C k).trace w n) (k+2) z
      play C w g k n a.1 ++ a.2 := by
  rw [play]
  rfl

private theorem read {t p i} (s : Bool) (facing : faces s p) (h : Visible C w g k t p i)
    (fuel : ℕ) (enough : order C w k t p s < fuel) :
    let a := chase g k ((logCA C k).trace w (arrival t p)) fuel (ticket C w k t p s i)
    play C w g k (arrival t p) a.1 ++ a.2 = route C w g t p i := by
  induction t generalizing p i s fuel with
  | zero =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    simp only [chase,fetch_at C w g k s facing h,h.2,Option.map_none,halted,List.nil_append,route]
  | succ t ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
    simp only [chase,fetch_at C w g k s facing h,route,Nat.add_sub_cancel]
    cases step : (g i (C.comp w (t+1) p).2).1 with
    | none => simp only [Option.map_none,halted,List.nil_append,Option.elim_none]
    | some j =>
      obtain ⟨d,j⟩ := j
      let next := side s (decide (p = 0)) d
      let u := p+move d
      have prev : Visible C w g k t u j := h.2 d j step
      obtain ⟨face,bound,eq,_⟩ := geometry t p s facing d
      simp only [Option.map_some,Option.elim_some]
      cases jump : gap s (decide (p = 0)) d with
      | zero =>
        have low := earlier C w g k facing h step jump
        rw [jump,add_zero] at eq
        rw [eq,← List.append_assoc,ih next face prev f (low.trans_le (Nat.le_of_lt_succ enough))]
      | succ n =>
        rw [jump] at eq bound
        have room : order C w k t u next < k+2 := by
          have := prev.seen.2 next face
          unfold order
          split <;> omega
        rw [eq,show arrival t u + (n+1) = arrival t u + 1 + n by omega,
          waiting C w g k _ n _ (by omega),ready,ih next face prev _ room]

theorem recover {t p i} (s : Bool) (facing : faces s p) (h : Visible C w g k t p i)
    (deadline : arrival t p < w.length) (lag : w.length ≤ arrival t p + k + 2) :
    ∃ z, play C w g k w.length z = route C w g t p i := by
  let n := w.length-(arrival t p+1)
  refine ⟨delay k n (ticket C w k t p s i),?_⟩
  have room : order C w k t p s < k+2 := by
    have := h.seen.2 s facing
    unfold order
    split <;> omega
  rw [show w.length = arrival t p + 1 + n by unfold n;omega,
    waiting C w g k _ n _ (by unfold n;omega),ready]
  exact read C w g k s facing h _ room

variable [Alphabet I]

set_option synthInstance.maxSize 256

private def scan (z : Cursor k I) :
    FiniteStateTransducer (Frame k X) (Cursor k I × Frame k X) where
  Q := Cursor k I × (Cursor k I × Frame k X)
  q0 := (z,default)
  δ q e := ((advance g k q.1 e).1,q.1,e)
  f := Prod.snd

private def emit (a : Cursor k I × Frame k X) := (advance g k a.1 a.2).2

private theorem scan_play (z : Cursor k I) (n : ℕ) (q : (scan g k z).Q) :
    ((scan g k z).scanr_q q ((List.range n).map ((logCA C k).trace w))).flatMap (emit g k) =
      play C w g k n q.1 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,scanr_q_append,
      List.flatMap_append,ih,play]
    exact congrArg (_ ++ ·) (List.append_nil _)

variable [Alphabet α] [Alphabet Γ]

theorem restartable {A : Advice α Γ} (graph : A.graph_language ∈ ℒ (CA_rt (α × Γ)))
    (cover : ∀ w, w ≠ [] → ∃ t p i, arrival t p < w.length ∧ w.length ≤ arrival t p + k + 2 ∧
      Visible C w g k t p i ∧ route C w g t p i = A w) :
    Fractional.WithRestarts A := by
  apply Chunks.of_guesses graph (fun z w => play C w g k w.length z)
  · intro z
    let T : TwoStageAdvice α (Cursor k I × Frame k X) := ⟨_,logCA C k,scan g k z⟩
    exact ⟨_,_,T,emit g k,fun w => scan_play C w g k z w.length (scan g k z).q0⟩
  · intro w ne
    obtain ⟨t,p,i,inside,late,h,eq⟩ := cover w ne
    have face : faces (decide (0 ≤ p)) p := by
      simp only [faces,decide_eq_true_eq]
      split <;> omega
    obtain ⟨z,hz⟩ := recover C w g k _ face h inside late
    exact ⟨z,hz.trans eq⟩

end CellularAutomata.UniformLocal.Motion
