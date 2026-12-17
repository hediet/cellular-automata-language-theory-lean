import CellularAutomata.proofs.advice_theory.fuel.limit

/-!
# Binary batching without a field-start track

Words starting with zero use the tape directly. On words starting with
one, a backward scan turns every odd-numbered one from the right into a
zero carrying a start flag. The even ones delimit the program headers.
This parses arbitrarily many jobs, with just one extra leading and one
trailing piece. No length or cut is given to the constructor.
-/

namespace CellularAutomata.Fuel.Batch

open CellAutomaton FiniteStateTransducer

private def mode : CArtTransducer Bool (Bool × Bool) where
  Q := Option Bool × Bool
  embed x := (x,x.getD false)
  δ _ c r := (r.1,c.2)
  project s := (s.1.getD false,s.2)

private theorem mode_spec (w : Word Bool) :
    mode.trace_rt w = w.map (fun a => (a,w[0]?.getD false)) := by
  have state (t : ℕ) (z : ℤ) :
      mode.nextt w t z = (word_to_config w (z+t),(word_to_config w z).getD false) := by
    induction t generalizing z with
    | zero => rw [Nat.cast_zero,add_zero]; rfl
    | succ t ih =>
      rw [nextt_succ,next_apply,ih,ih,ih]
      change (word_to_config w (z+1+t),_) = _
      rw [show z+1+(t:ℤ) = z+↑(t+1:ℕ) by omega]
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hin : i < w.length := by simpa using hi
  have zero := word_to_config_natcast_eq (show 0 < w.length by omega)
  rw [Nat.cast_zero] at zero
  simp only [trace_rt,List.getElem_map,List.getElem_range,trace_eq_comp,comp_apply,state,
    zero_add,word_to_config_natcast_eq hin,zero,List.getElem?_eq_getElem (show 0 < w.length by omega)]
  rfl

private def parse : FiniteStateTransducer (Bool × Bool) (Bool × Bool) where
  Q := Bool × Bool × Bool
  q0 := (false,false,false)
  δ s a := if a.1 && a.2 then (!s.1,s.1,!s.1) else (s.1,a.1,false)
  f := Prod.snd

def prepare : TwoStageAdvice Bool (Bool × Bool) := ⟨_,mode,parse⟩

def run (A : Advice Bool Bool) := prepare.advice.compose (Fields.each A)

theorem threeStage {A : Advice Bool Bool} (h : (Fields.each A).IsThreeStage) :
    (run A).IsThreeStage := h.precompose prepare

theorem direct (A : Advice Bool Bool) (w : Word Bool) (hw : 0 < w.idxOf true) :
    run A w = A w := by
  have first : w[0]? = some false := by
    cases w with
    | nil => simp at hw
    | cons a v => cases a <;> simp_all
  have skip (v : Word Bool) :
      parse.scanr (v.map (fun a => (a,false))) = v.map (fun a => (a,false)) := by
    induction v with
    | nil => rfl
    | cons a v ih => rw [List.map_cons,scanr_cons,ih]; simp [parse]
  change Fields.each A (parse.scanr (mode.trace_rt w)) = _
  rw [mode_spec,first,Option.getD_some,skip]
  simpa [Fields.encode] using Fields.each_fields A w []

theorem universal {A : Advice Bool Bool} (h : IsUniversalTape A) : IsUniversalTape (run A) := by
  intro approx hc
  obtain ⟨e,hpos,he⟩ := h approx hc
  refine ⟨e,hpos,?_⟩
  intro x i b limit
  obtain ⟨N,hN⟩ := he x i b limit
  refine ⟨N,fun w start len => ?_⟩
  rw [direct A w (by rw [start]; exact hpos.trans_le (Nat.left_le_pair _ _))]
  exact hN w start len

/-- `(r,s)` stands for a field `0^(r+1) 1 0^s`. Replace the first zero
by a one in the wire encoding. -/
def field (j : ℕ × ℕ) := query (j.1+1) (List.replicate j.2 false)

private def body : List (ℕ × ℕ) → ℕ → Word Bool
  | [], t => true :: List.replicate t false
  | j::js, t => true :: (List.replicate j.1 false ++ true :: (List.replicate j.2 false ++ body js t))

def input (p : ℕ) (jobs : List (ℕ × ℕ)) (t : ℕ) :=
  true :: (List.replicate p false ++ body jobs t)

theorem single (p r k s t : ℕ) :
    input p [(r,k+s)] t =
      (true :: (List.replicate p false ++ true :: query r (List.replicate k false))) ++
        query s (List.replicate t false) := by
  simp only [input,body,query,List.replicate_add,List.cons_append,List.append_assoc]

private def on (w : Word Bool) := w.map (fun a => (a,true))

private theorem flip (w : Word (Bool × Bool)) :
    (parse.scanr_reduce ((true,true)::w)).1 = !(parse.scanr_reduce w).1 := rfl

private theorem flag (w : Word (Bool × Bool)) :
    parse.scanr ((true,true)::w) =
      ((parse.scanr_reduce w).1,!(parse.scanr_reduce w).1) :: parse.scanr w := by
  rw [scanr_cons]; rfl

private theorem skip_zeros (n : ℕ) (w : Word Bool) :
    (parse.scanr_reduce (on (List.replicate n false ++ w))).1 = (parse.scanr_reduce (on w)).1 ∧
    parse.scanr (on (List.replicate n false ++ w)) =
      List.replicate n (false,false) ++ parse.scanr (on w) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [on,List.replicate_succ,List.cons_append,List.map_cons,scanr_cons,
      scanr_reduce_cons] at ih ⊢
    exact ⟨ih.1,congrArg ((false,false) :: ·) ih.2⟩

private theorem body_spec (js : List (ℕ × ℕ)) (t : ℕ) :
    (parse.scanr_reduce (on (body js t))).1 = true ∧
    parse.scanr (on (body js t)) =
      Fields.encode (js.map field ++ [List.replicate (t+1) false]) := by
  have cons (v : Word Bool) : on (true::v) = (true,true)::on v := rfl
  induction js with
  | nil =>
    have zeros := skip_zeros t []
    rw [List.append_nil] at zeros
    simp only [body,cons,flip,flag,zeros.1,zeros.2,
      show (parse.scanr_reduce (on [])).1 = false from rfl,show parse.scanr (on []) = [] from rfl]
    simp [Fields.encode,List.replicate_succ]
  | cons j js ih =>
    simp only [body,cons,flip,flag,(skip_zeros _ _).1,(skip_zeros _ _).2,
      ih.1,ih.2,List.map_cons,List.cons_append,Fields.encode_cons]
    simp [field,query,List.replicate_succ]

theorem spec (A : Advice Bool Bool) (p : ℕ) (jobs : List (ℕ × ℕ)) (t : ℕ) :
    run A (input p jobs t) =
      A (true :: List.replicate p false) ++ jobs.flatMap (fun j => A (field j)) ++
        A (List.replicate (t+1) false) := by
  change Fields.each A (parse.scanr (mode.trace_rt (input p jobs t))) = _
  have flags : parse.scanr (mode.trace_rt (input p jobs t)) =
      (true :: List.replicate p false).map (fun a => (a,false)) ++
        Fields.encode (jobs.map field ++ [List.replicate (t+1) false]) := by
    rw [mode_spec]
    change parse.scanr ((true,true)::on (List.replicate p false ++ body jobs t)) = _
    rw [flag,(skip_zeros _ _).2,(body_spec _ _).2,(skip_zeros _ _).1,(body_spec _ _).1]
    simp
  rw [flags,Fields.each_fields,List.flatMap_append,List.flatMap_map]
  simp

end CellularAutomata.Fuel.Batch
