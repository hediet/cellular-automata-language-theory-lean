import CellularAutomata.proofs.uniform_local.pace.sampler
import CellularAutomata.proofs.uniform_local.centered.equivalence

/-!
# Reading an exact prefix from a ray crossing

Guess the state of the backward scan at the cut. Everything else about
the marked prefix is then computed on the unmarked prefix alone. A bounded
number of middle children removes the overshoot of the last local step.
Neither guess depends on the target algebra.
-/

namespace CellularAutomata.UniformLocal.Pace.Mesh

open CellAutomaton

variable {α σ γ β : Type} {L K : ℕ}

private abbrev crop (f : γ → β) (d : ℕ) : Table (Option γ) (Option β) where
  Control := Unit
  Slot := Fin (d+1)
  start a := ((),fun _ => .leaf (.inl (a.map f)))
  step _ :=
    let main := fun j => Term.leaf (.inr (j,0))
    ((),fun i => if i.val = 0 then .node (main 0) (main 1) (main 2)
      else .leaf (.inr (1,⟨i.val-1,by omega⟩)))
  read _ := .leaf (.inr (Fin.last d))

private theorem cropped (f : γ → β) (C : CArtTransducer β Bool) (d : ℕ)
    (h : ℕ) (v : Word γ) (enough : d ≤ h) :
    let D := (crop f d).compile C
    D.project ((tip h v).eval D) =
      C.project ((tip (h-d) ((v.take (v.length-d)).map f)).eval C) := by
  let D := (crop f d).compile C
  have main (t : ℕ) (w : Word γ) : ((tip t w).eval D).2 0 = (tip t (w.map f)).eval C := by
    induction t generalizing w with
    | zero =>
      change C.embed (w.getLast?.map f) = C.embed (w.map f).getLast?
      rw [List.getLast?_map]
    | succ t ih =>
      rw [tip,tip,Term.eval,Term.eval]
      change C.δ (((tip t w.dropLast.dropLast).eval D).2 0)
        (((tip t w.dropLast).eval D).2 0) (((tip t w).eval D).2 0) = _
      rw [ih,ih,ih,List.map_dropLast,List.map_dropLast]
  have saved (j : ℕ) (hj : j ≤ d) (t : ℕ) (ht : j ≤ t) (w : Word γ) :
      ((tip t w).eval D).2 ⟨j,by omega⟩ = (tip (t-j) ((w.take (w.length-j)).map f)).eval C := by
    induction j generalizing t w with
    | zero => simpa using main t w
    | succ j ih =>
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      change ((tip t w.dropLast).eval D).2 ⟨j,by omega⟩ = _
      rw [ih (by omega) t (by omega),List.length_dropLast,List.dropLast_eq_take,List.take_take,
        min_eq_left (by omega),Nat.sub_sub,add_comm 1,Nat.succ_sub_succ_eq_sub]
  exact congrArg C.project (saved d le_rfl h enough v)

theorem drop_last_table (β : Type) [Alphabet β] (d : ℕ) :
    ∃ T : Table (Option β) (Option β), ∀ v : Word β, d < v.length →
      endpoint T v = root (v.take (v.length-d)) := by
  refine ⟨crop id d,fun v lt => Probe.identify fun C => ?_⟩
  rw [endpoint_eval,← eval_root _ v (List.ne_nil_of_length_pos (by omega)),root,
    cropped id C d _ _ (by omega),List.map_id,root,List.length_take,min_eq_left (by omega),
    show v.length-1-d = v.length-d-1 by omega]

variable [Alphabet α] [Alphabet σ]

theorem prepare (B : Advice α σ) (two : Nonempty B.IsTwoStageAdvice) :
    ∃ (I : Type) (_ : Alphabet I) (P : I → Table (Option α) (Option σ)),
      ∀ w k, 0 < k → k ≤ w.length → ∃ i, ∀ C : CArtTransducer σ Bool,
        ((P i).compile C).trace (w.take k) (k-1) = C.trace ((B w).take k) (k-1) := by
  obtain ⟨⟨T,rfl⟩⟩ := two
  let U (i : T.M.Q) : TwoStageAdvice α σ := ⟨_,T.C,{ T.M with q0 := i }⟩
  have work (i) : (U i).advice.HasCenteredCompiler :=
    Advice.IsTwoStageAdvice.centered ⟨U i,rfl⟩
  choose P _ ok using work
  refine ⟨_,inferInstance,P,fun w k pos le => ?_⟩
  let i := T.M.scanr_reduce ((T.C.trace_rt w).drop k)
  have same : (T.advice w).take k = (U i).advice (w.take k) := by
    change (T.M.scanr (T.C.trace_rt w)).take k = T.M.scanr_q i (T.C.trace_rt (w.take k))
    rw [T.C.trace_rt_is_causal.prefix]
    simpa [i,List.length_take,min_eq_left le] using
      T.M.scanr_append_take ((T.C.trace_rt w).take k) ((T.C.trace_rt w).drop k)
  refine ⟨i,fun C => ?_⟩
  rw [same]
  simpa only [List.length_take,min_eq_left le] using ok i Bool C (w.take k) trivial
    (List.ne_nil_of_length_pos (by simp;omega))

theorem readers [Alphabet β] (T : Table (Option σ) (Option γ)) (B : Advice α σ)
    (two : Nonempty B.IsTwoStageAdvice) (f : γ → β) (positive : 0 < L) (K b : ℕ) :
    ∃ (I : Type) (_ : Alphabet I) (F : I → Table (Option α) (Option β)),
      ∀ (w : Word α) (x : ℕ), x < w.length →
        ∀ (s : Site L K) (t : ℕ), (t:ℤ)+pos (x/L) s = x →
        ∀ j h v, Holds T (B w) t (pos (x/L) s) j h v →
        ∀ d ≤ b, d ≤ h → ∃ i,
          endpoint (F i) (w.take (x+1)) = tip (h-d) ((v.take (v.length-d)).map f) := by
  let _ : NeZero L := ⟨positive.ne'⟩
  obtain ⟨J,inst,P,prep⟩ := prepare B two
  choose Q read using fun (s : Site L K) (r : Fin L) => crossing (α := σ) positive s r
  let I := J × Site L K × Fin L × T.Slot × Fin (b+1)
  let F (i : I) :=
    (((P i.1).comp (Q i.2.1 i.2.2.1)).comp (selectSlot T i.2.2.2.1)).comp (crop f i.2.2.2.2.val)
  refine ⟨I,inferInstance,F,fun w x lt s t hit j h v stored d small enough => ?_⟩
  obtain ⟨a,ready⟩ := prep w (x+1) (by omega) lt
  let r : Fin L := ⟨x%L,Nat.mod_lt _ positive⟩
  let V := (B w).take (x+1)
  have len : V.length = x+1 := by simp [V,lt]
  have tick : V.length-1 = L*(x/L)+r.val := by rw [len,Nat.add_sub_cancel];exact (Nat.div_add_mod ..).symm
  refine ⟨(a,s,r,j,⟨d,by omega⟩),?_⟩
  apply Probe.identify
  intro C
  let U := selectSlot T j
  let D := (crop f d).compile C
  rw [endpoint_eval,show (w.take (x+1)).length = x+1 by simp [lt]]
  change ((((P a).comp (Q s r)).comp U).comp (crop f d) |>.compile C).trace _ _ = _
  rw [← (Table.comp_hom (crop f d) C _).some.trace_eq,← (Table.comp_hom U D _).some.trace_eq,
    ← (Table.comp_hom (Q s r) (U.compile D) _).some.trace_eq,ready]
  have localHit : Holds T V t (pos (x/L) s) j h v := by
    rw [Holds,show T.run V t (pos (x/L) s) = T.run (B w) t (pos (x/L) s) from ?_]
    · exact stored
    apply UnitRate.local_run
    intro l lo hi
    have := advice_len B w
    rw [word_to_config_apply,word_to_config_apply]
    split_ifs <;> first | rfl | omega | simp only [V,List.getElem_take]
  change ((Q s r).compile (U.compile D)).trace V _ = _
  rw [← len,read s r _ _ V (List.ne_nil_of_length_pos (by omega)) _ tick t (by omega)]
  change ((selectSlot T j).compile D).comp _ _ _ = _
  rw [selected,localHit]
  exact cropped f C d h v enough

end CellularAutomata.UniformLocal.Pace.Mesh
