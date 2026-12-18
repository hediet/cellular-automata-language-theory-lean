import CellularAutomata.proofs.advice_theory.chunks.cuts
import CellularAutomata.proofs.advice_theory.chunks.edits
import CellularAutomata.proofs.advice_theory.chunks.retiming

/-!
# Recovering narrow chunks from a checked copy

Run the narrow reader on just the header, guessing its incoming backward
state. Reblocking the trace is important: the header spaces letters apart
rather than giving a long delay *after* the input. Fixed right quotients
and inverse substitutions suffice, even for guesses of the wrong length.
-/

namespace CellularAutomata.Chunks

open CellAutomaton MenuTests Advice.MenuLinks

variable {α β X Δ : Type} [Alphabet α] [Alphabet β] [Alphabet X] [Alphabet Δ]
  {b c d : ℕ} {g : Word X → Word β}

private theorem slice (C : CArtTransducer X Δ) (t : Word X) (v : Word Δ) :
    Test fun w => (C.trace_rt (w ++ t)).drop w.length = v := by
  have const (P : Prop) : Test fun _ : Word X => P :=
    Test.fold (fun _ _ => ()) () (fun _ => P)
  induction t using List.reverseRecOn generalizing v with
  | nil =>
    refine (const ([] = v)).congr fun w => ?_
    rw [List.append_nil,List.drop_eq_nil_of_le (by simp)]
  | append_singleton s a ih =>
    have step (w : Word X) : (C.trace_rt (w ++ (s ++ [a]))).drop w.length =
        (C.trace_rt (w ++ s)).drop w.length ++ [C.trace (w ++ s ++ [a]) (w ++ s).length] := by
      rw [← List.append_assoc,C.trace_rt_snoc,List.drop_append_of_le_length (by simp)]
    cases v using List.reverseRecOn with
    | nil => exact (const False).congr fun w => by simp [step]
    | append_singleton v x =>
      let B := toRtCa (C.map_project fun y => decide (y = x))
      have last : Test fun w => C.trace ⟬w ++ s ++ [a]⟭ (w ++ s).length = x := by
        refine ⟨B.rightQuotientWord (s ++ [a]),fun w => ?_⟩
        rw [CA_rt.rightQuotientWord_spec,← List.append_assoc,← trace_L]
        change decide (C.trace (w ++ s ++ [a]) ((w ++ s ++ [a]).length-1) = x) = true ↔ _
        simp
      exact ((ih v).conj last).congr fun w => by rw [step,List.append_singleton_inj]

attribute [local instance] pieceAlphabet

open PrefixStableProof in
theorem trace_of_tests (log : Word α → X) (test : ∀ x, Test fun w => log w = x) :
    ∃ C : CArtTransducer α X, ∀ w : Word α, C.trace w (w.length-1) = log w := by
  let bits := fun w x => decide (log w = x)
  obtain ⟨B,spec⟩ := Advice.probe_of_rt_bits (Advice.identity α) bits (fun x =>
    Test.iff_rt.mp ((test x).congr (fun w => by simp [bits])))
  refine ⟨B.map_project first_true_or_default,fun w => ?_⟩
  have hit : B.trace w (w.length-1) = bits w := congrFun spec w
  rw [trace_of_map_project,Function.comp_apply,hit]
  exact first_true_or_default_spec _

private theorem reblock (C : CArtTransducer X Δ) (f : α → Word X)
    (size : ∀ a, (f a).length ≤ b+1) :
    ∃ D : CArtTransducer α (Piece Δ b), ∀ (p : Word α) (a : α),
      C.trace_rt ((p ++ [a]).flatMap f) =
        C.trace_rt (p.flatMap f) ++ (D.trace (p ++ [a]) p.length).val := by
  let last := fun w : Word α => w.getLast?.getD default
  let log := fun w : Word α => (⟨(C.trace_rt (w.dropLast.flatMap f ++ f (last w))).drop
    (w.dropLast.flatMap f).length,by simpa using size (last w)⟩ : Piece Δ b)
  have key (a : α) : Test fun w => last w = a := by
    refine (Test.fold (fun _ x => x) default (· = a)).congr fun w => ?_
    cases w using List.reverseRecOn <;> simp [last,List.foldl_append]
  have test (x : Piece Δ b) : Test fun w => log w = x := by
    refine (Test.any fun a => (key a).conj (prior ((slice C (f a) x.val).flatMap f))).congr ?_
    intro w
    rw [Subtype.ext_iff]
    exact ⟨fun ⟨a,e,h⟩ => by subst a;exact h,fun h => ⟨last w,rfl,h⟩⟩
  obtain ⟨B,spec⟩ := trace_of_tests log test
  refine ⟨B,fun p a => ?_⟩
  have hit : B.trace (p ++ [a]) p.length = log (p ++ [a]) := by
    simpa using spec (p ++ [a])
  rw [hit]
  simp only [log,last,List.dropLast_concat,List.getLast?_concat,Option.getD_some,
    List.flatMap_append,List.flatMap_singleton]
  rw [← LCellAutomaton.scan_temporal_independence C (p.flatMap f) (f a),
    List.take_append_drop]

/-- Replaying a guess on a substitution costs at most the product of
the two widths. No balance test or lower bound on the block size is needed. -/
theorem GuessAt.precomp (h : GuessAt g c) (f : α → Word X)
    (size : ∀ a, (f a).length ≤ b+1) (budget : (c+1)*(b+1) ≤ d+1) :
    GuessAt (fun w => g (w.flatMap f)) d := by
  obtain ⟨Y,inst,T,out,width,run⟩ := h
  obtain ⟨C,step⟩ := reblock T.C f size
  let u := fun w : Word α => fun i => (T.M.scanr_q i (T.C.trace_rt (w.flatMap f))).flatMap out
  let B := (Advice.identity α).map (fun _ => (default : β))
  have guess (i) : GuessAt (fun w => u w i) d := by
    refine Advice.guesses_of_updates (u := u) (fun _ => rfl) (C.final_output_probe B) C
      (fun w => (C.final_output_probe_disclosure B w).symm) ?_ i
    intro t j
    refine ⟨T.M.scanr_reduce_q j t.val,(T.M.scanr_q j t.val).flatMap out,?_,?_⟩
    · apply (flatMap_length_le out width _).trans
      rw [FiniteStateTransducer.scanr_q_len]
      exact (Nat.mul_le_mul_left _ t.property).trans budget
    intro p a eq
    have hit : C.trace (p ++ [a]) p.length = t := by
      simpa [CArtTransducer.final_output_probe] using eq
    unfold u
    rw [step,hit,FiniteStateTransducer.scanr_q_append,List.flatMap_append]
  have done : (fun w => u w T.M.q0) = (fun w => g (w.flatMap f)) :=
    funext fun w => run (w.flatMap f)
  rw [← done]
  exact guess _

namespace Retiming

open PackedCopy

variable {A : Advice α β} {r : ℕ}

omit [Alphabet β] in
private theorem erase_guess {u : Word α → Word (Option β)} (h : GuessAt u c) :
    GuessAt (fun w => erase (u w)) c := by
  obtain ⟨Y,inst,T,out,width,run⟩ := h
  refine ⟨_,_,T,fun y => erase (out y),fun y => ?_,fun w => ?_⟩
  · have le := flatMap_length_le (q := 1) (Option.toList (α := β))
      (by rintro (_|_) <;> simp) (out y)
    rw [one_mul] at le
    exact le.trans (width y)
  simp only [← run,erase,List.flatMap_assoc]

theorem narrow (graph : A.graph_language ∈ ℒ (CA_rt (α × β)))
    (h : (advice r A).IsChunkedAt 1) : A.IsChunkedAt (2*r+7) := by
  obtain ⟨I,inst,u,linked,guesses⟩ := h.observableMenu.guesses
    (Advice.rt_closed_implies_weak_rt_closed h.chunked.closed_and_menu.1.some)
  let predict := fun i w => erase (u (front r w) i)
  refine of_guesses_at graph predict (fun i => ?_) (fun w => ?_)
  · have re := (guesses i).precomp (front r ∘ fun a => [a])
      (b := r+3) (d := 2*r+7) (by intro a;simp) (by omega)
    have expand (w : Word α) :
        w.flatMap (front (β := β) r ∘ fun a => [a]) = front r w := by
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [List.flatMap_cons,ih]
        exact (front_append r [a] w).symm
    simpa only [predict,expand] using erase_guess re
  obtain ⟨v,size,read⟩ := recover (r := r) (A := A) w []
  obtain ⟨i,pre,long⟩ := linked.cover (front r w) v
  rw [one_mul,size] at long
  refine ⟨i,(read _ pre).trans ?_⟩
  rw [List.append_nil,List.take_of_length_le (by simpa using long)]

end Retiming
end CellularAutomata.Chunks
