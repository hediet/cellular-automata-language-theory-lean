import CellularAutomata.proofs.advice_theory.chunks.balance
import CellularAutomata.proofs.advice_theory.chunks.collapse
import CellularAutomata.proofs.advice_theory.packet_restarts.choice

/-!
# A finite cover by unchecked chunks

A failed guess can have any length. Test its length on its two-stage
word and replace unbalanced guesses by blanks. The graph test can then
select among honest length-preserving candidates.
-/

namespace CellularAutomata.Chunks

open Fractional

variable {α Γ X ι : Type} [Alphabet α] [Alphabet Γ] [Alphabet X]

def Guess (g : Word α → Word Γ) : Prop :=
  ∃ (X : Type) (_ : Alphabet X) (T : TwoStageAdvice α X) (f : X → Word Γ),
    ∀ w, (T.advice w).flatMap f = g w

namespace Log

open FiniteStateTransducer

variable {I β : Type} (step : I → X → I × Word β) (feed : ℕ → X)

def play : ℕ → I → Word β
  | 0,_ => []
  | n+1,i =>
    let a := step i (feed n)
    play n a.1 ++ a.2

/-- Each prefix of the log, entered in its actual backward state, has
supplied all but `K` of the corresponding output letters. -/
def Prompt (K : ℕ) : ℕ → I → Prop
  | 0,_ => True
  | n+1,i => n+1 ≤ (play step feed (n+1) i).length + K ∧
    Prompt K n (step i (feed n)).1

variable [Alphabet I] (f : β → Γ) (z : Word Γ)

private def scan (start : I) : FiniteStateTransducer X (I × X × Bool) where
  Q := I × Bool × (I × X × Bool)
  q0 := (start,true,default)
  δ q x := ((step q.1 x).1,false,q.1,x,q.2.1)
  f q := q.2.2

private def emit (a : I × X × Bool) :=
  (step a.1 a.2.1).2.map f ++ if a.2.2 then z else []

omit [Alphabet Γ] in
private theorem scanned (start : I) (n : ℕ) (q : (scan step start).Q) :
    ((scan step start).scanr_q q ((List.range n).map feed)).flatMap (emit step f z) =
      (play step feed n q.1).map f ++ if q.2.1 ∧ n ≠ 0 then z else [] := by
  induction n generalizing q with
  | zero => simp [scanr_q,play]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,scanr_q_append,
      List.flatMap_append,ih,play,List.map_append]
    change (play step feed n (step q.1 (feed n)).1).map f ++
        (if false = true ∧ n ≠ 0 then z else []) ++
        [((q.1,feed n,q.2.1) : I × X × Bool)].flatMap (emit step f z) = _
    simp [emit,List.append_assoc]

omit [Alphabet Γ] in
private theorem early (s : I) (K n : ℕ) (q : (scan step s).Q)
    (h : Prompt step feed K n q.1) (j : ℕ) (le : j ≤ n) :
    j ≤ start (emit step f z) ((scan step s).scanr_q q ((List.range n).map feed)) j + K := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    rw [Prompt] at h
    rcases eq_or_lt_of_le le with rfl|lt
    · rw [start,List.take_of_length_le (by simp),scanned,List.length_append,List.length_map]
      omega
    rw [start,List.range_succ,List.map_append,List.map_singleton,scanr_q_append,
      List.take_append_of_le_length (by simpa using Nat.le_of_lt_succ lt)]
    exact ih _ h.2 (by omega)

omit [Alphabet Γ] in
theorem presentation {B : Advice α X} (two : Nonempty B.IsTwoStageAdvice)
    (tape : Word α → ℕ → X) (eq : ∀ w, B w = (List.range w.length).map (tape w))
    (s : I) :
    ∃ (U : TwoStageAdvice α (I × X × Bool)) (out : I × X × Bool → Word Γ), ∀ w,
      (U.advice w).flatMap out = (play step (tape w) w.length s).map f ++
        (if w.length ≠ 0 then z else []) ∧
      ∀ K, Prompt step (tape w) K w.length s → ∀ j ≤ w.length,
        j ≤ start out (U.advice w) j + K := by
  obtain ⟨T,rfl⟩ := two
  let M := scan step s
  let U : TwoStageAdvice α (I × X × Bool) :=
    ⟨_,T.C,FiniteStateTransducer.comp M T.M⟩
  refine ⟨U,emit step f z,fun w => ?_⟩
  have tape_eq : U.advice w = M.scanr ((List.range w.length).map (tape w)) := by
    rw [← eq]
    exact congrFun (FiniteStateTransducer.compose_spec2 M T.M) (T.C.trace_rt w)
  rw [tape_eq]
  constructor
  · simpa only [scanr,M,scan,true_and] using scanned step (tape w) f z s w.length M.q0
  · exact fun K h => early step (tape w) f z s K w.length M.q0 h

omit [Alphabet Γ] in
/-- Read a finite log from right to left. The rightmost entry can
also supply a fixed guessed suffix, even when its own chunk is empty. -/
theorem guess {B : Advice α X} (two : Nonempty B.IsTwoStageAdvice)
    (tape : Word α → ℕ → X) (eq : ∀ w, B w = (List.range w.length).map (tape w))
    (start : I) :
    Guess (fun w => (play step (tape w) w.length start).map f ++
      if w.length ≠ 0 then z else []) := by
  obtain ⟨U,out,h⟩ := presentation step f z two tape eq start
  exact ⟨_,_,U,out,fun w => (h w).1⟩

end Log

/-- Keep everything before the last marked letter, or nothing if there
is no mark. The flag lets the scan combine adjacent chunks. -/
def beforeLast (mark : Γ → Bool) : Word Γ → Bool × Word Γ
  | [] => (false,[])
  | b :: v =>
    let t := beforeLast mark v
    (mark b || t.1, if t.1 then b :: t.2 else t.2)

omit [Alphabet Γ] in
theorem beforeLast_append (mark : Γ → Bool) (u v : Word Γ) :
    beforeLast mark (u ++ v) = ((beforeLast mark u).1 || (beforeLast mark v).1,
      (if (beforeLast mark v).1 then u else (beforeLast mark u).2) ++ (beforeLast mark v).2) := by
  induction u with
  | nil => simp [beforeLast]
  | cons a u ih =>
    simp only [List.cons_append,beforeLast,ih]
    cases (beforeLast mark v).1 <;> cases (beforeLast mark u).1 <;> simp

omit [Alphabet Γ] in
open FiniteStateTransducer in
/-- The last input position may supply a fixed additional chunk before
the cut. This also works with empty chunks on either side of the mark. -/
theorem Guess.cutBeforeLast {g : Word α → Word Γ} (h : Guess g) (mark : Γ → Bool) (z : Word Γ) :
    Guess (fun w => (beforeLast mark (g w ++ if w.isEmpty then [] else z)).2) := by
  obtain ⟨X,inst,T,f,run⟩ := h
  let finish := fun (a : X) (last : Bool) => if last then f a ++ z else f a
  let M : FiniteStateTransducer X (X × Bool × Bool) :=
    { Q := Bool × Bool × X × Bool × Bool
      q0 := (false,true,default)
      δ q a := ((beforeLast mark (finish a q.2.1)).1 || q.1,false,a,q.1,q.2.1)
      f q := q.2.2 }
  let emit := fun x : X × Bool × Bool =>
    let v := finish x.1 x.2.2
    if x.2.1 then v else (beforeLast mark v).2
  let expand := fun v : Word X => v.flatMap f ++ if v.isEmpty then [] else z
  have scan (v : Word X) :
      (M.scanr_reduce v).1 = (beforeLast mark (expand v)).1 ∧
      (M.scanr_reduce v).2.1 = v.isEmpty ∧
      (M.scanr v).flatMap emit = (beforeLast mark (expand v)).2 := by
    induction v with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons a v ih =>
      have step : expand (a :: v) = finish a v.isEmpty ++ expand v := by
        cases v <;> simp [expand,finish]
      rw [step,beforeLast_append,scanr_reduce_cons,scanr_cons,List.flatMap_cons,ih.2.2]
      dsimp only [M,emit] at ih ⊢
      rw [ih.1,ih.2.1]
      exact ⟨rfl,rfl,rfl⟩
  refine ⟨_,_,⟨_,T.C,M.comp T.M⟩,emit,fun w => ?_⟩
  have eq := congrFun (compose_spec2 M T.M) (T.C.trace_rt w)
  change ((M.comp T.M).scanr _).flatMap emit = _
  rw [eq]
  refine (scan (T.advice w)).2.2.trans ?_
  simp only [expand,run,List.isEmpty_iff,← List.length_eq_zero_iff,advice_len]

private def emit (f : X → Word Γ) (a : X × Bool) : Word Γ :=
  if a.2 then f a.1 else [default]

omit [Alphabet X] in
private theorem expand (f : X → Word Γ) (w : Word X) (b : Bool) :
    (w ⨂ List.replicate w.length b).flatMap (emit f) =
      if b then w.flatMap f else List.replicate w.length default := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons,List.replicate_succ,List.zip_cons_cons,List.flatMap_cons,ih]
    cases b <;> simp [emit,List.replicate_succ]

theorem Guess.repair {g : Word α → Word Γ} (h : Guess g) :
    ∃ B : Advice α Γ, WithRestarts B ∧ ∀ w, (g w).length = w.length → B w = g w := by
  classical
  obtain ⟨X,inst,T,f,eq⟩ := h
  let good : Language X := {v | (v.flatMap f).length = v.length}
  let signal := Advice.broadcastLanguage_two_stage_of_language_rt good (Balance.length_rt f)
  let U := zip_two_stage T (compose_two_stage signal.witness T)
  let B : Advice α Γ :=
    ⟨fun w => if (g w).length = w.length then g w else List.replicate w.length default,
      fun w => by split <;> simp_all only [List.length_replicate]⟩
  refine ⟨B,restartable_iff_chunked.mpr ⟨_,_,U,emit f,?_⟩,fun w balanced =>
    ite_eq_left balanced⟩
  intro w
  rw [zip_spec,compose_two_stage_spec,Function.comp_apply,signal.spec]
  change (T.advice w ⨂ List.replicate (T.advice w).length (decide (T.advice w ∈ good))).flatMap
    (emit f) = _
  rw [expand]
  have test : T.advice w ∈ good ↔ (g w).length = w.length := by
    change ((T.advice w).flatMap f).length = (T.advice w).length ↔ _
    rw [eq,advice_len]
  simp only [decide_eq_true_eq,test,eq,advice_len]
  rfl

theorem of_guesses [Fintype ι] {A : Advice α Γ}
    (graph : A.graph_language ∈ ℒ (CA_rt (α × Γ)))
    (g : ι → Word α → Word Γ) (compute : ∀ i, Guess (g i))
    (hit : ∀ w, w ≠ [] → ∃ i, g i w = A w) : WithRestarts A := by
  choose B hB agrees using fun i => (compute i).repair
  apply restartable_of_cover graph B hB
  intro w ne
  obtain ⟨i,eq⟩ := hit w ne
  exact ⟨i,(agrees i w (by rw [eq,advice_len])).trans eq⟩

end CellularAutomata.Chunks
