import CellularAutomata.proofs.advice_theory.fields.trace

namespace CellularAutomata.Fields

open CellAutomaton FiniteStateTransducer UniformLocal

variable {α β Γ : Type}

/-- Split at every designated start, treating the first position as a start
even when its flag is clear. The pair holds the first field and the rest. -/
private def splitFrom : α → Word (α × Bool) → Word α × List (Word α)
  | x, [] => ([x],[])
  | x, (y,b)::ys =>
    let rest := splitFrom y ys
    if b then ([x],rest.1::rest.2) else (x::rest.1,rest.2)

def split : Word (α × Bool) → List (Word α)
  | [] => []
  | (x,_)::xs => (splitFrom x xs).1 :: (splitFrom x xs).2

def normalize : Word (α × Bool) → Word (α × Bool)
  | [] => []
  | (x,_)::xs => (x,true)::xs

theorem encode_split (w : Word (α × Bool)) : encode (split w) = normalize w := by
  have aux (x : α) (xs : Word (α × Bool)) : ∃ u us,
      splitFrom x xs = (x::u,us) ∧ xs = u.map (fun y => (y,false)) ++ encode us := by
    induction xs generalizing x with
    | nil => exact ⟨[],[],rfl,rfl⟩
    | cons y ys ih =>
      obtain ⟨u,us,eq,tail⟩ := ih y.1
      rcases y with ⟨y,_|_⟩
      · exact ⟨y::u,us,by simp [splitFrom,eq],by simp [tail]⟩
      · exact ⟨[],(y::u)::us,by simp [splitFrom,eq],by simp [tail]⟩
  cases w with
  | nil => rfl
  | cons x xs =>
    obtain ⟨u,us,eq,tail⟩ := aux x.1 xs
    simp only [split,normalize,eq,encode_cons,mark_cons,List.cons_append]
    rw [tail]

@[simp] theorem normalize_len (w : Word (α × Bool)) : (normalize w).length = w.length := by
  cases w <;> rfl

theorem flat_len (A : Advice α Γ) (us : List (Word α)) :
    (us.flatMap A.f).length = (encode us).length := by
  induction us <;> simp_all [encode,List.length_flatMap]

/-- Apply a transformation independently to all fields and concatenate. -/
def each (A : Advice α Γ) : Advice (α × Bool) Γ where
  f w := (split w).flatMap A.f
  len w := by rw [flat_len,encode_split,normalize_len]

theorem each_two (A : Advice α Γ) (a b : α) (r : ℕ) (v : Word α) :
    each A (List.replicate r (a,false) ++ (b,true)::v.map (fun x => (x,false))) =
      A (List.replicate r a) ++ A (b::v) := by
  have tail (x : α) (u : Word α) :
      splitFrom x (u.map (fun y => (y,false))) = (x::u,[]) := by
    induction u generalizing x with
    | nil => rfl
    | cons y ys ih => simp [splitFrom,ih]
  have head (n : ℕ) :
      splitFrom a (List.replicate n (a,false) ++ (b,true)::v.map (fun x => (x,false))) =
        (List.replicate (n+1) a,[b::v]) := by
    induction n with
    | zero => simp [splitFrom,tail]
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append,splitFrom,ih]
      simp [List.replicate_succ]
  cases r with
  | zero =>
    have nil : A [] = [] := List.eq_nil_of_length_eq_zero (A.len [])
    simp [each,split,tail,nil]
  | succ r =>
    rw [List.replicate_succ]
    simp [each,split,head]

variable [Alphabet α] [Alphabet β] [Alphabet Γ]

private def normalizeCA (α : Type) [Alphabet α] : CArtTransducer (α × Bool) (α × Bool) where
  Q := Option (α × Bool) × Bool
  embed x := (x,true)
  δ _ _ r := (r.1,false)
  project s := ((s.1.getD default).1,s.2 || (s.1.getD default).2)

private theorem normalize_spec (w : Word (α × Bool)) :
    (normalizeCA α).trace_rt w = normalize w := by
  have state (t : ℕ) (p : ℤ) : (normalizeCA α).nextt w t p =
      (word_to_config w (p+t),decide (t=0)) := by
    induction t generalizing p with
    | zero => rw [Nat.cast_zero,add_zero];rfl
    | succ t ih =>
      rw [nextt_succ,next_apply]
      change (((normalizeCA α).nextt w t (p+1)).1,false) = _
      rw [ih,show p+1+(t:ℤ) = p+↑(t+1:ℕ) by omega]
      rfl
  apply List.ext_getElem (by simp)
  intro i hi _
  have hin : i < w.length := by simpa using hi
  simp only [trace_rt,List.getElem_map,List.getElem_range,trace_eq_comp,comp_apply,state,
    zero_add,word_to_config_natcast_eq hin]
  cases w with
  | nil => simp at hin
  | cons x xs => cases i <;> simp [normalize,normalizeCA]

private def reset (M : FiniteStateTransducer β Γ) :
    FiniteStateTransducer (β × Bool) Γ where
  Q := M.Q × Γ
  q0 := (M.q0,default)
  δ s x :=
    let next := M.δ s.1 x.1
    (if x.2 then M.q0 else next,M.f next)
  f := Prod.snd

omit [Alphabet β] in
private theorem reset_spec (M : FiniteStateTransducer β Γ) (us : List (Word β)) :
    ((reset M).scanr_reduce (encode us)).1 = M.q0 ∧
      (reset M).scanr (encode us) = us.flatMap M.scanr := by
  induction us with
  | nil => exact ⟨rfl,rfl⟩
  | cons u us ih =>
    have aux (v : Word β) :
        ((reset M).scanr_reduce (v.map (fun y => (y,false)) ++ encode us)).1 =
          M.scanr_reduce v ∧
        (reset M).scanr (v.map (fun y => (y,false)) ++ encode us) =
          M.scanr v ++ us.flatMap M.scanr := by
      induction v with
      | nil => exact ih
      | cons x xs step =>
        simp only [List.map_cons,List.cons_append,scanr_cons,scanr_reduce_cons,step.2]
        simp only [reset] at step ⊢
        simp [step.1]
    cases u with
    | nil => exact ih
    | cons x xs =>
      have step := aux xs
      simp only [encode_cons,mark_cons,List.cons_append,scanr_cons,scanr_reduce_cons,
        step.2,List.flatMap_cons]
      simp only [reset] at step ⊢
      simp [step.1]

/-- Arbitrarily many restarts, including consecutive starts, need no
externally supplied lengths or field identifiers. -/
theorem each_twoStage (T : TwoStageAdvice α Γ) :
    (each T.advice).IsUniformlyLocallySimulatable := by
  let R := restart T.C
  let M := reset T.M
  have eq : each T.advice = ((normalizeCA α).advice.compose R.advice).compose M.advice := by
    apply advice_eq_iff
    funext w
    change (split w).flatMap T.advice.f =
      (reset T.M).scanr ((restart T.C).trace_rt ((normalizeCA α).trace_rt w))
    rw [normalize_spec,← encode_split,trace_fields,(reset_spec _ _).2,List.flatMap_map]
    rfl
  rw [eq]
  exact ((normalizeCA α).simulatable.comp R.simulatable).comp (scan_simulatable M)

end CellularAutomata.Fields
