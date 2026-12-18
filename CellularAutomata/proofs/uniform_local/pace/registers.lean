import CellularAutomata.proofs.uniform_local.pace.compare

/-!
# Online control of finite string registers

`View f` means that the instruction `f p a` can be read from a finite
trace alphabet on reaching `p ++ [a]`. The instruction may itself
contain words; the alphabet, not the type of words, bounds its range.
Each new register copies one old register and appends one such word.
The equality test lets a *subsequent* machine observe the number of
distinct values in a bank. There is no instantaneous feedback.
-/

namespace CellularAutomata.UniformLocal.Readers

open CellAutomaton Chunks

variable {X Y Z W I β : Type}

def View (f : Word X → X → Y) : Prop :=
  ∃ (D : Type) (_ : Alphabet D) (C : CArtTransducer X D) (read : D → Y),
    ∀ (p : Word X) (a : X), read (C.trace ⟬p ++ [a]⟭ p.length) = f p a

namespace View

variable {f : Word X → X → Y} {g : Word X → X → Z}

theorem map (h : View f) (u : Y → Z) : View (fun p a => u (f p a)) := by
  obtain ⟨D,fin,C,d,eq⟩ := h
  exact ⟨_,fin,C,u ∘ d,fun p a => congrArg u (eq p a)⟩

variable [Alphabet X]

theorem pair (h : View f) (k : View g) (u : Y → Z → W) :
    View (fun p a => u (f p a) (g p a)) := by
  obtain ⟨D,fin,C,d,eq⟩ := h
  obtain ⟨E,fin',C',e,eq'⟩ := k
  exact ⟨_,inferInstance,C ⨂ C',fun z => u (d z.1) (e z.2),fun p a => by
    simp only [ca_zip_trac,eq,eq']⟩

theorem letter : View (fun (_ : Word X) a => a) := by
  refine ⟨_,inferInstance,ca_trace_id_word X,id,fun p a => ?_⟩
  have h : ((ca_trace_id_word X).trace_rt (p ++ [a]))[p.length]'(by simp) = a := by
    simp [ca_trace_id_scan_temporal]
  simpa only [id_eq,trace_rt,List.getElem_map,List.getElem_range] using h

omit [Alphabet X] in
theorem all [Alphabet I] [Alphabet Y] {F : Word X → X → I → Y}
    (each : ∀ i, View fun p a => F p a i) : View F := by
  have concrete (i) : ∃ C : CArtTransducer X Y,
      ∀ (p : Word X) (a : X), C.trace ⟬p ++ [a]⟭ p.length = F p a i := by
    obtain ⟨D,fin,C,d,eq⟩ := each i
    exact ⟨C.map_project d,fun p a => by rw [trace_of_map_project];exact eq p a⟩
  choose C eq using concrete
  refine ⟨_,inferInstance,ProdCA C,id,fun p a => ?_⟩
  funext i
  rw [id,trace_eq_comp,ProdCA.comp]
  exact eq i p a

variable [Alphabet Z]

private def watch (C : CArtTransducer X Y) (z : Z) (step : Z → Y → Z) :
    CArtTransducer X Z where
  Q := C.Q × Z
  embed a := (C.embed a,z)
  δ l m r := (C.δ l.1 m.1 r.1,step m.2 (C.project m.1))
  project := Prod.snd

omit [Alphabet X] in
theorem previous (h : View f) (state : Word X → Z) (step : Z → Y → Z)
    (eq : ∀ p a, state (p ++ [a]) = step (state p) (f p a)) :
    View (fun p _ => state p) := by
  obtain ⟨D,fin,C,d,read⟩ := h
  let A := watch C (state []) (fun s x => step s (d x))
  have raw (w : Word X) (t : ℕ) (i : ℤ) : (A.nextt w t i).1 = C.nextt w t i := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      rw [nextt_succ,next_apply,nextt_succ,next_apply]
      change C.δ _ _ _ = _
      rw [ih,ih,ih]
  refine ⟨_,inferInstance,A,id,fun p a => ?_⟩
  induction p using List.reverseRecOn generalizing a with
  | nil => rfl
  | append_singleton p b ih =>
    rw [id,List.length_append,List.length_singleton,trace_eq_comp,comp_apply,nextt_succ,next_apply]
    change step (A.trace _ p.length) (d (C.project (A.nextt _ p.length 0).1)) = state (p ++ [b])
    rw [raw,eq,← read]
    simp only [trace_eq_comp,comp_apply]
    rw [LCellAutomaton.scan_temporal_independence_at_0 A (p ++ [b]) [a] p.length (by simp),
      LCellAutomaton.scan_temporal_independence_at_0 C (p ++ [b]) [a] p.length (by simp)]
    exact congrArg (fun s => step s (d (C.trace ⟬p ++ [b]⟭ p.length))) (ih b)

omit [Alphabet X] in
theorem delay (state : Word X → Z) (h : View (fun p a => state (p ++ [a]))) :
    View (fun p _ => state p) := h.previous state (fun _ z => z) (fun _ _ => rfl)

end View

structure Player (X β : Type) where
  R : Type
  [finite : Alphabet R]
  cmd : Word X → X → R → R × Word β
  seen : View cmd

attribute [instance] Player.finite

namespace Player

variable (P : Player X β)

def val : Word X → P.R → Word β :=
  List.reverseRec (motive := fun _ => P.R → Word β) (fun _ => [])
    (fun p a v i => v (P.cmd p a i).1 ++ (P.cmd p a i).2)

@[simp] theorem empty (i : P.R) : P.val [] i = [] := by simp [val]

theorem snoc (p : Word X) (a : X) (i : P.R) :
    P.val (p ++ [a]) i = P.val p (P.cmd p a i).1 ++ (P.cmd p a i).2 := by
  simp only [val,List.reverseRec_concat]

variable [Alphabet X]

theorem guess (i : P.R) : Guess (fun w => P.val w i) := by
  obtain ⟨D,fin,C,d,eq⟩ := P.seen
  let step := fun r x => d x r
  have read (w : Word X) (s : Word X) (r : P.R) :
      Log.play step (C.trace ⟬w ++ s⟭) w.length r = P.val w r := by
    induction w using List.reverseRecOn generalizing s r with
    | nil => simp [Log.play]
    | append_singleton p a ih =>
      have atEnd : d (C.trace ⟬p ++ [a] ++ s⟭ p.length) = P.cmd p a := by
        rw [← eq,trace_eq_comp,comp_apply,LCellAutomaton.scan_temporal_independence_at_0
          _ _ _ _ (by simp)];rfl
      rw [List.length_append,List.length_singleton,Log.play,snoc]
      simp only [step,atEnd]
      rw [List.append_assoc]
      exact congrArg (· ++ (P.cmd p a r).2) (ih (a::s) (P.cmd p a r).1)
  have two : Nonempty C.advice.IsTwoStageAdvice := ⟨⟨_,ca_to_two_stage_advice_eq _⟩⟩
  have h := Log.guess step id [] two (fun w => C.trace w) (fun _ => rfl) i
  have run (w : Word X) : Log.play step (C.trace w) w.length i = P.val w i := by
    simpa using read w [] i
  simpa only [run,List.map_id,ite_self,List.append_nil] using h

end Player

structure Bank (X I β : Type) where
  P : Player X β
  Key : Type
  [finite : Alphabet Key]
  reg : I → Key → P.R
  live : Word X → I → Key → Bool
  seen : View (fun p a => live (p ++ [a]))

attribute [instance] Bank.finite

namespace Bank

variable (B : Bank X I β) [Alphabet β]

def out (w : Word X) (i : I) : Finset (Word β) :=
  (Finset.univ.filter (B.live w i · = true)).image fun k => B.P.val w (B.reg i k)

theorem mem {w : Word X} {i : I} {v : Word β} :
    v ∈ B.out w i ↔ ∃ k, B.live w i k = true ∧ B.P.val w (B.reg i k) = v := by
  simp [out]

variable [Alphabet X]

private theorem equal (i : I) (j k : B.Key) : View (fun p a =>
    decide (B.P.val (p ++ [a]) (B.reg i j) = B.P.val (p ++ [a]) (B.reg i k))) := by
  obtain ⟨C,eq⟩ := ℒ_CA_rt_iff.mp
    ((B.P.guess (B.reg i j)).equal_rt (B.P.guess (B.reg i k)))
  refine ⟨_,inferInstance,C.toCellAutomaton,id,fun p a => ?_⟩
  apply Bool.eq_iff_iff.mpr
  have len : (p ++ [a]).length - 1 = p.length := by simp
  rw [id,decide_eq_true_eq,← len,trace_L,eq]
  rfl

theorem wide [Alphabet I] (K : ℕ) : View (fun p a i => decide (K ≤ (B.out (p ++ [a]) i).card)) := by
  apply View.all
  intro i
  let same := fun (p : Word X) (a : X) (j k : B.Key) =>
    decide (B.P.val (p ++ [a]) (B.reg i j) = B.P.val (p ++ [a]) (B.reg i k))
  have eq : View same := View.all (fun j => View.all (fun k => B.equal i j k))
  let test := fun (live : I → B.Key → Bool) (matrix : B.Key → B.Key → Bool) =>
    decide (K ≤ ((Finset.univ.filter (live i · = true)).image matrix).card)
  convert B.seen.pair eq test using 1
  funext p a
  let w := p ++ [a]
  let code := fun (v : Word β) (k : B.Key) => decide (v = B.P.val w (B.reg i k))
  have inj : Set.InjOn code (B.out w i) := by
    intro u hu v _ e
    obtain ⟨k,_,rfl⟩ := (B.mem.mp hu)
    have := congrFun e k
    simp [code] at this
    exact this.symm
  have size := Finset.card_image_of_injOn inj
  rw [out,Finset.image_image] at size
  exact congrArg (fun n => decide (K ≤ n)) size.symm

end Bank

end CellularAutomata.UniformLocal.Readers
