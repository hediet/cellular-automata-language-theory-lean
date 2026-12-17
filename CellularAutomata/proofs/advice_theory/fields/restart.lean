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

private theorem splitFrom_encode (x : α) (u : Word α) (us : List (Word α)) :
    splitFrom x (u.map (fun y => (y,false)) ++ encode us) = (x::u,split (encode us)) := by
  induction u generalizing x with
  | nil =>
    induction us with
    | nil => rfl
    | cons v vs ih =>
      cases v with
      | nil => exact ih
      | cons y v => rw [encode_cons,mark_cons,List.cons_append]; rfl
  | cons y u ih => simp [splitFrom,ih]

/-- Empty pieces require no flag and contribute no output. -/
theorem each_encode (A : Advice α Γ) (us : List (Word α)) :
    each A (encode us) = us.flatMap A.f := by
  change (split (encode us)).flatMap A.f = _
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | nil =>
      have nil : A [] = [] := List.eq_nil_of_length_eq_zero (A.len [])
      rw [List.flatMap_cons,nil,List.nil_append]
      exact ih
    | cons x u =>
      rw [encode_cons,mark_cons,List.cons_append,split,splitFrom_encode]
      simp only [List.flatMap_cons,ih]

theorem each_fields (A : Advice α Γ) (u : Word α) (us : List (Word α)) :
    each A (u.map (fun x => (x,false)) ++ encode us) = A u ++ us.flatMap A.f := by
  rw [← each_encode]
  cases u with
  | nil =>
    have nil : A [] = [] := List.eq_nil_of_length_eq_zero (A.len [])
    rw [nil]; rfl
  | cons x u =>
    simp only [each,List.map_cons,List.cons_append,split,splitFrom_encode,List.flatMap_cons]

theorem each_two (A : Advice α Γ) (a b : α) (r : ℕ) (v : Word α) :
    each A (List.replicate r (a,false) ++ (b,true)::v.map (fun x => (x,false))) =
      A (List.replicate r a) ++ A (b::v) := by
  simpa [encode] using each_fields A (List.replicate r a) [b::v]

/-- A complete, explicitly marked field, possibly ending at the word boundary. -/
structure Piece (w : Word (α × Bool)) (l : ℕ) (v : Word α) : Prop where
  fits : l+v.length ≤ w.length
  cell : ∀ j (hj : j < v.length), w[l+j]'(by omega) = (v[j],decide (j=0))
  stop : ∀ h : l+v.length < w.length, (w[l+v.length]'h).2 = true

theorem each_at (A : Advice α Γ) (w : Word (α × Bool)) (i : ℕ) (hi : i < w.length)
    (first : (w[0]'(by omega)).2 = true) :
    ∃ l v, l ≤ i ∧ i < l+v.length ∧ Piece w l v ∧ (each A w)[i]? = (A v)[i-l]? := by
  have norm : w = encode (split w) := by
    rw [encode_split]
    cases w with
    | nil => rfl
    | cons x xs => cases x; simp [normalize] at first ⊢;exact first
  clear first
  rw [norm,each_encode]
  rw [norm] at hi
  clear norm
  generalize split w = ss at hi ⊢
  induction ss generalizing i with
  | nil => simp [encode] at hi
  | cons u us ih =>
    rw [encode_cons,List.length_append,mark_len] at hi
    rw [encode_cons,List.flatMap_cons]
    by_cases inside : i < u.length
    · refine ⟨0,u,Nat.zero_le _,by omega,⟨by simp,?_,?_⟩,?_⟩
      · intro j hj
        simp [List.getElem_append_left,mark,hj]
      · intro h
        simp only [Nat.zero_add,List.length_append,mark_len] at h
        simp only [Nat.zero_add,List.getElem_append_right (by simp : (mark u).length ≤ u.length),
          mark_len,Nat.sub_self]
        suffices ∀ t : List (Word α), ∀ ht : 0 < (encode t).length,
            ((encode t)[0]'ht).2 = true from this us (by omega)
        intro t
        induction t with
        | nil => simp [encode]
        | cons v vs ih => cases v with
          | nil => exact ih
          | cons x xs => simp
      · rw [List.getElem?_append_left (by simpa using inside : i < (A u).length),Nat.sub_zero]
    obtain ⟨l,v,lo,up,piece,out⟩ := ih (i-u.length) (by omega)
    refine ⟨u.length+l,v,by omega,by omega,⟨?_,?_,?_⟩,?_⟩
    · have := piece.fits
      rw [List.length_append,mark_len]; omega
    · intro j hj
      rw [List.getElem_append_right (by simp;omega)]
      simp only [mark_len,Nat.add_assoc,Nat.add_sub_cancel_left,piece.cell j hj]
    · intro h
      rw [List.length_append,mark_len] at h
      rw [List.getElem_append_right (by simp;omega)]
      simp only [mark_len,Nat.add_assoc,Nat.add_sub_cancel_left,piece.stop (by omega)]
    · rw [List.getElem?_append_right (by simp; omega : (A u).length ≤ i),
        advice_len,out,Nat.sub_sub]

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
def each_twoStage (T : TwoStageAdvice α Γ) : (each T.advice).IsTwoStageAdvice := by
  refine ⟨⟨T.β × Bool,(restart T.C).compose_trace_rt (normalizeCA α),reset T.M⟩,?_⟩
  apply advice_eq_iff
  funext w
  change (reset T.M).scanr (((restart T.C).compose_trace_rt (normalizeCA α)).trace_rt w) =
    (split w).flatMap T.advice.f
  rw [compose_trace_rt_spec,Function.comp_apply,normalize_spec,← encode_split,
    trace_fields,(reset_spec _ _).2,List.flatMap_map]
  rfl

/-- Keep the common boundaries even when an intermediate job discards its input. -/
def starts (α : Type) : Advice (α × Bool) Bool :=
  ⟨fun w => (normalize w).map Prod.snd, by simp⟩

def starts_cart (α : Type) [Alphabet α] : (starts α).is_cart_advice := by
  refine ⟨(normalizeCA α).map_project Prod.snd,advice_eq_iff (funext fun w => ?_)⟩
  change ((normalizeCA α).map_project Prod.snd).trace_rt w = (normalize w).map Prod.snd
  rw [← normalize_spec]
  simp [trace_rt]

omit [Alphabet α] [Alphabet β] [Alphabet Γ] in
theorem each_comp (A : Advice α β) (B : Advice β Γ) :
    each (A.compose B) = ((each A).zip (starts α)).compose (each B) := by
  apply advice_eq_iff
  funext w
  have tags (us : List (Word α)) :
      (us.flatMap A.f).zip ((encode us).map Prod.snd) = encode (us.map A.f) := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [List.flatMap_cons,encode_cons,List.map_append,List.zip_append (by simp),
        ih,List.map_cons,encode_cons]
      congr 1
      apply List.ext_getElem (by simp)
      intro i _ _
      simp [mark]
  change (split w).flatMap (B.f ∘ A.f) =
    each B (((split w).flatMap A.f).zip ((normalize w).map Prod.snd))
  rw [← encode_split,tags,each_encode,List.flatMap_map]
  rfl

omit [Alphabet α] [Alphabet β] [Alphabet Γ] in
theorem each_zip (A : Advice α β) (B : Advice α Γ) :
    each (A.zip B) = (each A).zip (each B) := by
  apply advice_eq_iff
  funext w
  change (split w).flatMap (A.zip B).f = ((split w).flatMap A.f).zip ((split w).flatMap B.f)
  induction split w with
  | nil => rfl
  | cons u us ih => rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,
      List.zip_append (by simp),ih]; rfl

def merge (x : (α × Bool) × Bool) := (x.1.1,x.1.2 || x.2)

omit [Alphabet Γ] in
/-- An inner start or an outer start suffices. The implicit first start
must not depend on either of the two bits in the input. -/
theorem each_each (A : Advice α Γ) : each (each A) = (each A).lift merge := by
  apply advice_eq_iff
  funext w
  have norm (v : Word (α × Bool)) : each A (normalize v) = each A v := by
    rw [← encode_split,each_encode]; rfl
  have tags (us : List (Word (α × Bool))) :
      (encode us).map merge = encode (us.flatMap split) := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      have head : (mark u).map merge = normalize u := by
        cases u with
        | nil => rfl
        | cons => simp [normalize,merge,Function.comp_def]
      rw [encode_cons,List.map_append,head,ih,← encode_split,List.flatMap_cons]
      simp only [encode,List.flatMap_append]
  change (split w).flatMap (each A).f = each A (w.map merge)
  have same : normalize (w.map merge) = (normalize w).map merge := by
    cases w <;> simp [normalize,merge]
  rw [← norm,same,← encode_split,tags,each_encode,List.flatMap_assoc]
  rfl

end CellularAutomata.Fields
