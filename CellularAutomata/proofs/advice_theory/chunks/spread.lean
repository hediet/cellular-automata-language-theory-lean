import CellularAutomata.proofs.advice_theory.chunks.narrow

/-!
# Spreading a chunk across the header of a checked copy

The prefix probe sees the original input letter at the first cell of
its block. Its value stays constant throughout the block. A backward
counter selects consecutive pairs from the old chunk; only the first
cell changes the old state. The suffix emits fixed pieces independently
of the state, allowing both blank padding and a binary delimiter.
-/

namespace CellularAutomata.Chunks.Retiming

open CellAutomaton MenuTests Advice.MenuLinks

variable {α β X I : Type} {A : Advice α β} {r : ℕ}

private abbrev Slot (I : Type) (r : ℕ) := I × Fin (r+4)

private def endSlot (r : ℕ) (i : I) : Slot I r := (i,⟨r+3,by omega⟩)

private def splitStep (move : X → I → I × Piece β (2*r+7))
    (out : (α × β) ⊕ Bool → Piece (Option β) 1) :
    Token α β × X → Slot I r → Slot I r × Piece (Option β) 1
  | (.inr b,_), s => (s,out b)
  | (.inl _,x), (i,k) =>
    let t := move x i
    let j := if k.val = 0 then endSlot r t.1 else (i,⟨k.val-1,by omega⟩)
    (j,⟨((t.2.val.map some).drop (2*k.val)).take 2,List.length_take_le ..⟩)

variable [Alphabet α] [Alphabet β] [Alphabet X]

private theorem signal (C : CArtTransducer α X) :
    ∃ D : CArtTransducer (Token α β) (Token α β × X), ∀ (v : Word (Token α β)) (a : Token α β),
      D.trace (v ++ [a]) v.length = (a,(C.final_output_probe A).value (read (v ++ [a]))) := by
  let last := fun w : Word (Token α β) => w.foldl (fun _ a => a) default
  let value := (C.final_output_probe A).value
  have letter (a : Token α β) : Test fun w => last w = a := Test.fold _ _ (· = a)
  have bit (x : X) : Test fun p => value p = x := by
    refine ⟨toRtCa (C.map_project fun y => decide (y = x)),fun p => ?_⟩
    rw [CA_rt_L_iff]
    exact decide_eq_true_iff
  let log := fun w => (last w,value (read w))
  have tests (x : Token α β × X) : Test fun w => log w = x := by
    refine ((letter x.1).conj (((bit x.2).flatMap Option.toList).flatMap leftLetters)).congr
      fun w => ?_
    simp [log,Prod.ext_iff,read,PackedCopy.erase]
  obtain ⟨D,ok⟩ := trace_of_tests log tests
  exact ⟨D,fun v a => by simpa [log,last,value,List.foldl_append] using ok (v ++ [a])⟩

theorem spread_guess (h : A.IsChunkedAt (2*r+7))
    (out : (α × β) ⊕ Bool → Piece (Option β) 1) :
    ∃ g, GuessAt g 1 ∧ ∀ p (w : Word ((α × β) ⊕ Bool)),
      g (front r p ++ w.map Sum.inr) = (A p).map some ++ w.flatMap (fun b => (out b).val) := by
  obtain ⟨I,inst,last,u,X,fin,C,move,empty,done,step⟩ := h.table
  obtain ⟨D,spec⟩ := signal (A := A) C
  let update := fun (v : Slot I r → Word (Option β)) x i =>
    let t := splitStep move out x i
    v t.1 ++ t.2.val
  let row := fun w : Word (Token α β) => (D.trace_rt w).foldl update (fun _ => [])
  have next (w : Word (Token α β)) (a : Token α β) :
      row (w ++ [a]) = update (row w) (D.trace (w ++ [a]) w.length) := by
    unfold row
    rw [D.trace_rt_snoc,List.foldl_append]
    rfl
  refine ⟨fun w => row w (endSlot r last),?_,?_⟩
  · let B := advice r A
    refine Advice.guesses_of_updates (u := row) (fun _ => rfl) (D.final_output_probe B) D
      (fun w => (D.final_output_probe_disclosure B w).symm) ?_ _
    intro x i
    refine ⟨(splitStep move out x i).1,_,(splitStep move out x i).2.property,fun w a eq => ?_⟩
    have d : D.trace (w ++ [a]) w.length = x := by
      simpa [CArtTransducer.final_output_probe] using eq
    rw [next,d]
  have header (p : Word α) (i : I) : row (front r p) (endSlot r i) = (u p i).map some := by
    induction p using List.reverseRecOn generalizing i with
    | nil => rw [empty];rfl
    | append_singleton p a ih =>
      let t := move ((C.final_output_probe A).value (p ++ [a])) i
      let part := fun k => (front (β := β) r p ++ [.inl (some a)]) ++
        List.replicate k (.inl none)
      have readPart (k) : read (part k) = p ++ [a] := by
        induction k with
        | zero =>
          simp only [part,List.replicate_zero,List.append_nil,read_append,read_front]
          rfl
        | succ k ih =>
          rw [show part (k+1) = part k ++ [.inl none] by simp [part,List.replicate_succ'],
            read_append,ih]
          exact List.append_nil _
      have portion (k : ℕ) (h : k < r+4) :
          row (part k) (i,⟨k,h⟩) = (u p t.1).map some ++ (t.2.val.map some).take (2*(k+1)) := by
        induction k with
        | zero =>
          have e := readPart 0
          simp only [part,List.replicate_zero,List.append_nil] at e ⊢
          rw [next,spec,e]
          exact congrArg (· ++ (t.2.val.map some).take 2) (ih t.1)
        | succ k hk =>
          have e : part (k+1) = part k ++ [.inl none] := by simp [part,List.replicate_succ']
          rw [e,next,spec,← e,readPart]
          rw [Nat.mul_succ 2 (k+1),List.take_add,← List.append_assoc]
          exact congrArg (· ++ ((t.2.val.map some).drop (2*(k+1))).take 2) (hk (by omega))
      rw [front_append,front_singleton,step,List.map_append]
      have full := portion (r+3) (by omega)
      rw [List.take_of_length_le (by rw [List.length_map];have := t.2.property;omega)] at full
      simpa only [part,endSlot,t,List.append_assoc,List.singleton_append] using full
  have suffix (v : Word (Token α β)) (w : Word ((α × β) ⊕ Bool)) (i : Slot I r) :
      row (v ++ w.map Sum.inr) i = row v i ++ w.flatMap (fun b => (out b).val) := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w a ih =>
      rw [List.map_append,List.map_singleton,← List.append_assoc,next,spec,
        List.flatMap_append,List.flatMap_singleton,← List.append_assoc,← ih]
      rfl
  intro p w
  dsimp only
  rw [suffix,header,done]

open Classical in
theorem spread (h : A.IsChunkedAt (2*r+7)) : (advice r A).IsChunkedAt 1 := by
  obtain ⟨g,guess,ok⟩ := spread_guess h (fun _ => ⟨[none,none],le_rfl⟩)
  have pad (w : Word ((α × β) ⊕ Bool)) :
      w.flatMap (fun _ => [none,none] : _ → Word (Option β)) = List.replicate (2*w.length) none := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons,ih,List.length_cons,Nat.mul_succ,add_comm,List.replicate_add]
      rfl
  have blank : GuessAt (fun w : Word (Token α β) => List.replicate w.length (none : Option β)) 1 :=
    ⟨_,_,ca_to_two_stage (ca_trace_id_word _),fun _ => [none],by simp,fun w => by
      simp only [← List.map_eq_flatMap,List.map_const',advice_len]⟩
  have graph := A.graph_language_in_ca_rt h.chunked.closed_and_menu.1.some
  have run := guess.branch blank (guard_rt graph r)
  refine Eq.mp (congrArg (GuessAt · 1) (funext fun w => ?_)) run
  by_cases yes : w ∈ guard r A
  · obtain ⟨z,hz,e⟩ := yes
    rw [ite_eq_left (show w ∈ guard r A from ⟨z,hz,e⟩),e,on_code hz,
      Nat.mul_assoc,← tail_length r z,code,tail,ok,List.length_map]
    exact congrArg (_ ++ ·) (pad _)
  simp [advice,yes]

theorem narrow_iff (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) (r : ℕ) :
    (advice r A).IsChunkedAt 1 ↔ A.IsChunkedAt (2*r+7) :=
  ⟨narrow graph,spread⟩

omit [Alphabet α] [Alphabet β] in
theorem menu_iff (A : Advice α β) (r : ℕ) :
    (∃ K, (advice r A).HasPrefixMenu K 1) ↔ ∃ K, A.HasPrefixMenu K (2*r+7) :=
  ⟨fun ⟨_,h⟩ => ⟨_,menu_of_retimed h⟩,fun ⟨_,h⟩ => ⟨_,menu h⟩⟩

end CellularAutomata.Chunks.Retiming
