import CellularAutomata.proofs.advice_theory.chunks.menu
import CellularAutomata.proofs.conditional.binary

/-!
# Spatial cost of chunked advice

Five phases, each exactly `n` steps: gather the trace in reverse order,
reverse it, scan, collect the prepared packets, spread them out. The
last two phases use the same two-stage preparation as the RT eliminator.
The clock does not depend on the maximum chunk size.
-/

namespace CellularAutomata

namespace Chunks.Spatial

open CellAutomaton FiniteStateTransducer MarkedPrefix.LT

variable {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ]
  {A : Advice α β} {B : Advice β Γ} {d : ℕ}

theorem ready (a : A.IsLtAdvice) (w : Word α) (t : ℕ)
    (enough : a.c*w.length ≤ t) :
    (StableTransform.C a).comp w t = word_to_config (A w) := by
  funext p
  by_cases inside : p ∈ w.range
  · have bounds : 0 ≤ p ∧ p < w.length := inside
    rw [StableTransform.spec a w (by omega) t p inside,ite_eq_left enough,
      word_to_config_apply,dite_eq_left (by rw [advice_len];exact bounds)]
    rfl
  rw [StableTransform.outside a w t p inside,word_to_config_apply,
    dite_eq_right (by rw [advice_len];exact inside)]

def snapshot (a : A.IsLtAdvice) (h : a.c ≤ d) : A.IsTimeAdvice (fun n => d*n) := by
  refine ⟨(StableTransform.C a).map_project (·.getD default),fun w => ?_⟩
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map,List.getElem_range,comp_of_map_project,ready a _ _ (Nat.mul_le_mul_right _ h),
    word_to_config_natcast_eq hi]
  rfl

def sequence {t : ℕ → ℕ} (a : A.IsTimeAdvice (fun n => d*n)) (b : B.IsTimeAdvice t) :
    (A.compose B).IsTimeAdvice (fun n => d*n + t n) := by
  let Q : QuiescentBorder := { C_orig := b.C }
  let stage : B.IsTimeAdvice t := by
    refine ⟨Q.C,fun w => ?_⟩
    rw [b.spec]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    rw [Q.spec w (by omega),ite_eq_left (by rw [WordCone_mem];omega)]
  exact IsTimeAdvice.compose (StableTransform.timer d) a stage Q.C_border_quiescent

private def thenN (a : A.IsTimeAdvice (fun n => d*n)) (b : B.IsNTimeAdvice) :
    (A.compose B).IsTimeAdvice (fun n => (d+1)*n) := by
  simp only [Nat.succ_mul]
  exact sequence a b

/-- For `n ≥ 2` hold the row from `d*n` through `2*d*(n-1)`.
At the singleton deadline the input itself selects the answer. -/
def linear (a : A.IsTimeAdvice (fun n => d*n)) : A.IsLtAdvice := by
  let X : FireThenRunInput α β (Option β) :=
    { a := a, sc := StableTransform.timer d, runtime := idCA (Option β)
      h_quiescent := fun _ _ _ => rfl }
  let out := fun x : Option α × Option β => x.2.getD ((A x.1.toList).headD default)
  refine ⟨2*d,((idCA (Option α)) ⨂ X.C).map_project out,fun w => ?_⟩
  apply List.ext_getElem (by simp)
  intro i hi _
  have inside : i < w.length := by simpa using hi
  rw [List.getElem_map,List.getElem_range,comp_of_map_project,ca_zip_comp,idCA.comp_spec]
  let t := 2*d*(w.length-1)
  by_cases ready : d*w.length ≤ t
  · have h : X.C.comp w t i = word_to_config (A w) i := by
      have eq := X.spec_post w (t-d*w.length) i
      change X.C.comp w (d*w.length + (t-d*w.length)) i =
        (idCA (Option β)).comp (word_to_config (A w)) _ i at eq
      rwa [Nat.add_sub_of_le ready,idCA.comp_spec] at eq
    rw [h,word_to_config_natcast_eq hi]
    rfl
  have one : w.length = 1 := by
    by_contra ne
    apply ready
    simpa [t,Nat.mul_left_comm,Nat.mul_assoc] using
      Nat.mul_le_mul_left d (show w.length ≤ 2*(w.length-1) by omega)
  have pre : X.C.comp w t i = none := X.spec_pre _ _ _ (Nat.lt_of_not_ge ready)
  rw [pre]
  change _ = out (word_to_config w i,none)
  rw [word_to_config_natcast_eq inside]
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp one
  have eq : i = 0 := by simp at inside;omega
  subst i
  obtain ⟨y,e⟩ := List.length_eq_one_iff.mp (show (A [x]).length = 1 by simp)
  simp [out,e]

private def gather (C : CArtTransducer α β) : CArtTransducer α β where
  Q := C.Q × Bool × β
  embed x := (C.embed x,x.isSome,default)
  δ l m r := (C.δ l.1 m.1 r.1,m.2.1,if l.2.1 then l.2.2 else C.project m.1)
  project s := s.2.2

omit [Alphabet α] in
private theorem gathered (C : CArtTransducer α β) (w : Word α) (i : ℕ) (hi : i < w.length)
    (t : ℕ) : (gather C).comp w (t+i+1) i = C.trace w t := by
  have sim (s : ℕ) (p : ℤ) : ((gather C).nextt w s p).1 = C.nextt w s p ∧
      ((gather C).nextt w s p).2.1 = (word_to_config w p).isSome := by
    induction s generalizing p with
    | zero => exact ⟨rfl,rfl⟩
    | succ s ih =>
      rw [nextt_succ,next_apply,nextt_succ,next_apply]
      refine ⟨?_,(ih p).2⟩
      change C.δ _ _ _ = _
      rw [(ih _).1,(ih _).1,(ih _).1]
  induction i with
  | zero =>
    rw [comp_apply,nextt_succ,next_apply]
    change (if ((gather C).nextt w t (-1)).2.1 then _
      else C.project ((gather C).nextt w t 0).1) = _
    rw [(sim _ _).2,(sim _ _).1]
    simp [word_to_config,trace_eq_comp,comp_apply]
  | succ i ih =>
    rw [comp_apply,nextt_succ,next_apply]
    change (if ((gather C).nextt w (t+(i+1)) (↑(i+1:ℕ)-1)).2.1 then _ else _) = _
    rw [(sim _ _).2,show (↑(i+1:ℕ):ℤ)-1 = i by omega,word_to_config_natcast_eq (by omega)]
    exact ih (by omega)

/-- At time `t n`, the last `n` origin samples are in reverse order. -/
def fromTrace {t : ℕ → ℕ} (C : CArtTransducer α β) (enough : ∀ n, n ≤ t n)
    (read : ∀ w : Word α, ∀ i, ∀ hi : i < w.length,
      C.trace w (t w.length-1-i) = (A w)[i]'(by simpa using hi)) :
    A.IsTimeAdvice t := by
  refine ⟨gather C,fun w => ?_⟩
  apply List.ext_getElem (by simp)
  intro i hi _
  have inside : i < w.length := by simpa using hi
  have := enough w.length
  rw [List.getElem_map,List.getElem_range,← read w i inside]
  simpa only [show t w.length-1-i+i+1 = t w.length by omega] using
    (gathered C w i inside (t w.length-1-i)).symm

private def traceRow (C : CArtTransducer α β) : C.advice.IsTimeAdvice (fun n => 2*n) := by
  let R := C.advice.compose (Advice.rev β)
  have rev : R.IsNTimeAdvice := by
    refine fromTrace C (fun _ => le_rfl) fun w i hi => ?_
    simp only [R,Advice.compose,Advice.rev,CArtTransducer.advice,Function.comp_apply,
      List.getElem_reverse,trace_rt,List.length_map,List.length_range,List.getElem_map,
      List.getElem_range]
  have e : R.compose (Advice.rev β) = C.advice :=
    advice_eq_iff (funext fun w => List.reverse_reverse _)
  have h := thenN (d := 1) (A := R) (by simpa using rev) Separation.reverseAtN
  rwa [e] at h

private def scan (M : FiniteStateTransducer α β) : CArtTransducer α β where
  Q := Option α × M.Q
  embed x := (x,M.q0)
  δ _ m r := (m.1,m.1.elim M.q0 (M.δ r.2))
  project s := M.f s.2

private def scanRow (M : FiniteStateTransducer α β) : M.advice.IsNTimeAdvice := by
  refine ⟨scan M,fun w => ?_⟩
  have frozen (t : ℕ) (i : ℤ) : ((scan M).nextt w t i).1 = word_to_config w i := by
    induction t with
    | zero => rfl
    | succ t ih => rw [nextt_succ,next_apply];exact ih
  have reached (t i : ℕ) (hi : w.length ≤ i+t) :
      ((scan M).nextt w t i).2 = M.scanr_reduce (w.drop i) := by
    induction t generalizing i with
    | zero =>
      rw [List.drop_eq_nil_of_le (by omega),scanr_reduce_empty]
      rfl
    | succ t ih =>
      rw [nextt_succ,next_apply]
      change (Option.elim ((scan M).nextt w t i).1 M.q0 (M.δ ((scan M).nextt w t (↑i+1)).2)) = _
      rw [frozen,← Nat.cast_succ,ih _ (by omega)]
      by_cases inside : i < w.length
      · rw [word_to_config_natcast_eq inside,← List.cons_getElem_drop_succ (h := inside),
          scanr_reduce_cons]
        rfl
      · rw [config_at,List.getElem?_eq_none (by omega),List.drop_eq_nil_of_le (not_lt.mp inside),
          scanr_reduce_empty]
        rfl
  change M.scanr w = _
  apply List.ext_getElem (by simp)
  intro i hi _
  have inside : i < w.length := by simpa using hi
  rw [List.getElem_map,List.getElem_range,comp_apply]
  change _ = M.f ((scan M).nextt w w.length i).2
  rw [reached _ _ (by omega)]
  exact scanr_get'_eq2 w ⟨i,inside⟩

def twoStage (T : TwoStageAdvice α β) : T.advice.IsTimeAdvice (fun n => 3*n) :=
  thenN (traceRow T.C) (scanRow T.M)

variable {q : ℕ} [NeZero q]

private def phase (q : ℕ) [NeZero q] (t : ℕ) : Fin q := ⟨t%q,Nat.mod_lt _ (NeZero.pos _)⟩

/-- Shift by `q-1` cells every `q` ticks. The left edge travels at unit
speed, freezing lane `i % q` of packet `i / q` as it passes position `i`. -/
private def spread (q : ℕ) [NeZero q] (β : Type) [Alphabet β] :
    CArtTransducer (Option (Packet q β)) β where
  Q := Bool × Fin q × Option (Packet q β) × β
  embed x := (x.isSome,phase q 0,x.join,default)
  δ l m _ :=
    let j := phase q (m.2.1.val+1)
    (l.1,j,if j.val = 0 then m.2.2.1 else l.2.2.1,
      if m.1 then (m.2.2.1.bind (· m.2.1)).getD default else m.2.2.2)
  project m := m.2.2.2

private theorem moving (v : Word (Option (Packet q β))) (t : ℕ) (p : ℤ) :
    let m := (spread q β).nextt v t p
    m.1 = (word_to_config v (p-t)).isSome ∧ m.2.1 = phase q t ∧
      m.2.2.1 = (word_to_config v (p-t+↑(t/q))).join := by
  dsimp only
  induction t generalizing p with
  | zero => simp [spread,embed_config]
  | succ t ih =>
    rw [nextt_succ,next_apply]
    let m := (spread q β).nextt v t p
    let l := (spread q β).nextt v t (p-1)
    change l.1 = _ ∧ phase q (m.2.1.val+1) = _ ∧
      (if (phase q (m.2.1.val+1)).val = 0 then m.2.2.1 else l.2.2.1) = _
    have step : phase q (m.2.1.val+1) = phase q (t+1) := by
      rw [show m.2.1 = _ from (ih p).2.1]
      exact Fin.ext (Nat.mod_add_mod t q 1)
    rw [step,show l.1 = _ from (ih _).1,show m.2.2.1 = _ from (ih _).2.2,
      show l.2.2.1 = _ from (ih _).2.2,show p-1-t = p-↑(t+1:ℕ) by omega]
    refine ⟨rfl,rfl,?_⟩
    change (if (t+1)%q = 0 then _ else _) = _
    split
    next yes =>
      rw [Nat.succ_div_of_mod_eq_zero yes,
        show p-↑(t+1:ℕ)+↑(t/q+1:ℕ) = p-t+↑(t/q) by omega]
    next no => rw [Nat.succ_div_of_mod_ne_zero no]

private theorem spread_at (v : Word (Option (Packet q β))) (i : ℕ) (hi : i < v.length)
    (t : ℕ) (after : i+1 ≤ t) :
    (spread q β).comp v t i = (v[i/q]?.join.bind (· (phase q i))).getD default := by
  have tick (s : ℕ) :
      (spread q β).comp v (s+1) i =
        if (word_to_config v (↑i-s)).isSome then
          ((word_to_config v (↑i-s+↑(s/q))).join.bind (· (phase q s))).getD default
        else (spread q β).comp v s i := by
    have h := moving v s i
    rw [comp_apply,nextt_succ,next_apply]
    let m := (spread q β).nextt v s i
    change (if m.1 then (m.2.2.1.bind (· m.2.1)).getD default else m.2.2.2) = _
    rw [show m.1 = _ from h.1,show m.2.2.1 = _ from h.2.2,show m.2.1 = _ from h.2.1]
    rfl
  induction t, after using Nat.le_induction with
  | base =>
    rw [tick,sub_self,zero_add,config_at,ite_eq_left]
    rw [show (0:ℤ) = ↑(0:ℕ) by rfl,word_to_config_natcast_eq (by omega)]
    rfl
  | succ t ht ih =>
    rw [tick,ite_eq_right,ih]
    simp [word_to_config,show ¬ t ≤ i by omega]

private def row (C : CArtTransducer α β) : Advice α β :=
  ⟨fun v => (List.range v.length).map fun i : ℕ => C.comp v v.length i,by simp⟩

private def packets (q : ℕ) [NeZero q] (β : Type) [Alphabet β] :=
  (row (collect (Packet q β))).compose (row (spread q β))

private theorem unpack {v : Word (Option (Packet q β))} {y : Word β} (s : Train v y)
    (len : y.length = v.length) : packets q β v = y := by
  let x := row (collect (Packet q β)) v
  have hx : x.length = v.length := advice_len ..
  apply List.ext_getElem (by rw [advice_len,len])
  intro i _ hi
  have ix : i < x.length := by omega
  have pos : q*(i/q) < y.length := (Nat.mul_div_le i q).trans_lt hi
  have mark := s.inside _ pos
  have entry : x[i/q]? = some (some (block q y (q*(i/q)))) := by
    simp only [x,row,List.getElem?_map,List.getElem?_range (mark.1.trans_lt mark.2),
      Option.map_some,s.collected _ pos,ite_eq_left (mark.2.trans_le (Nat.le_add_left _ (i/q)))]
  change ((List.range x.length).map fun j : ℕ => (spread q β).comp x x.length j)[i]'(by simp [ix]) = _
  rw [List.getElem_map,List.getElem_range,spread_at _ i ix _ ix,entry]
  change y[q*(i/q)+i%q]?.getD default = _
  rw [Nat.div_add_mod,List.getElem?_eq_getElem hi]
  rfl

theorem realized (T : TwoStageAdvice α (Option (Packet q β))) (A : Advice α β)
    (ready : ∀ w, Nonempty (Train (T.advice w) (A w))) :
    Nonempty (A.IsTimeAdvice (fun n => 5*n)) := by
  have same : (T.advice.compose (row (collect (Packet q β)))).compose (row (spread q β)) = A :=
    advice_eq_iff (funext fun w => unpack (ready w).some (by simp))
  rw [← same]
  exact ⟨thenN (thenN (twoStage T) ⟨collect (Packet q β),fun _ => rfl⟩)
    ⟨spread q β,fun _ => rfl⟩⟩

end Chunks.Spatial

namespace Advice

variable {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β}

theorem IsChunked.spatial (h : A.IsChunked) :
    Nonempty (A.IsTimeAdvice (fun n => 5*n)) := by
  obtain ⟨c,X,inst,T,f,width,run⟩ := isChunked_iff_exists_chunkedAt.mp h
  let q := 2*(c+1)
  let : NeZero q := ⟨by unfold q;omega⟩
  apply Chunks.Spatial.realized (compose_two_stage (Chunks.prepare f q) T)
  intro w
  rw [compose_two_stage_spec,Function.comp_apply,← run]
  exact ⟨(Chunks.train f _ (fun x => Nat.mul_le_mul_left 2 (width x))).choose⟩

theorem IsChunked.lt (h : A.IsChunked) : Nonempty A.IsLtAdvice :=
  ⟨Chunks.Spatial.linear h.spatial.some⟩

end Advice
end CellularAutomata
