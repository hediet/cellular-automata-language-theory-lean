import CellularAutomata.proofs.uniform_local.pace.summary

/-!
# One chunk per arrival

Measure arrival at the *edge* between -1 and 0. At every cell exactly
one predecessor then has equal arrival, including the two central cells.
The input-presence bit tells which side we are on throughout the relevant
cone. An exit names a register one or two frames earlier.

Any CA can supply the names. In particular we can pass through a finite
feature of the earlier site without knowing its coordinates or how far
along the equal-arrival diagonal the search will go.
-/

namespace CellularAutomata.UniformLocal.Diagonal

open CellAutomaton
open Motion (arrival move)
open Flat (near)
open UnitRate (row at_dir run_step)

def frame (t : ℕ) (p : ℤ) := t + (max p (-1-p)).toNat

theorem frame_bounds (t : ℕ) (p : ℤ) : frame t p ≤ arrival t p ∧ arrival t p ≤ frame t p + 1 := by
  unfold frame arrival
  omega

def dir (right : Bool) : Fin 3 := if right then 2 else 0
def skip (side : Bool) (d : Fin 3) (prev : Bool) : Fin 2 :=
  if d = 1 ∨ side ≠ prev then 0 else 1

theorem stay (t : ℕ) (p : ℤ) :
    let q := p+move (dir (decide (0 ≤ p)))
    frame t q = frame (t+1) p ∧ decide (0 ≤ q) = decide (0 ≤ p) := by
  by_cases h : 0 ≤ p <;> simp [dir,h,move,frame] <;> omega

theorem leave (t : ℕ) (p : ℤ) (d : Fin 3) (exit : d ≠ dir (decide (0 ≤ p))) :
    let q := p+move d
    frame t q + (skip (decide (0 ≤ p)) d (decide (0 ≤ q))).val + 1 = frame (t+1) p := by
  fin_cases d <;> by_cases h : 0 ≤ p <;>
    simp [skip,dir,move,frame,h] at exit ⊢ <;> (try split_ifs) <;> omega

variable {α β X : Type}

def Stored (T : Table (Option α) (Option β)) (w : Word α) (t : ℕ) (p : ℤ) (i : T.Slot)
    (v : Word β) :=
  ∃ h, ((T.run w t p).2 i).close = tip h v ∧ v.length ≤ h+1

variable (T : Table (Option α) (Option β)) (C : CArtTransducer α (T.Slot → X)) (w : Word α)

def Predecessor (label : ℕ → ℤ → T.Slot → X) (t : ℕ) (p : ℤ) (x : Fin 2 × X) (u : Word β) :=
  ∃ s q i, s < t ∧ arrival s q ≤ arrival t p ∧ frame s q + x.1.val + 1 = frame t p ∧
    label s q i = x.2 ∧ Stored T w s q i u

def Earlier := Predecessor T w (C.comp w)

def memory (k : ℕ) (X : Type) := T.Control × Bool × (T.Slot → Summary k β (Fin 2 × X))

def init (k : ℕ) (a : Option α) : memory T k X :=
  ((T.start a).1,a.isSome,fun i => reduce Empty.elim ((T.start a).2 i))

def update {k : ℕ} (f : Fin 3 → memory T k X) (names : Fin 3 → T.Slot → X) :
    memory T k X :=
  let step := T.step (fun d => (f d).1)
  let right := (f 1).2.1
  let get := fun j : Fin 3 × T.Slot =>
    let state := f j.1
    let s := state.2.2 j.2
    if j.1 = dir right then s else name (skip right j.1 state.2.1,names j.1 j.2) s
  (step.1,right,fun i => reduce get (step.2 i))

variable [Alphabet α] [Alphabet β] [Alphabet X]

set_option synthInstance.maxSize 1024

def search : CArtTransducer α (T.Slot → Answer (budget T) β (Fin 2 × X)) where
  Q := C.Q × memory T (budget T) X
  alphabetQ := by unfold memory;infer_instance
  embed a := (C.embed a,init T _ a)
  δ l m r := (C.δ l.1 m.1 r.1,update T (near l.2 m.2 r.2)
    (fun d => C.project (near l.1 m.1 r.1 d)))
  project q := fun i => finish (q.2.2.2 i)

private def state (t : ℕ) (p : ℤ) : memory T (budget T) X :=
  ((search T C).nextt w t p).2

private theorem source (t : ℕ) (p : ℤ) : ((search T C).nextt w t p).1 = C.nextt w t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    change C.δ _ _ _ = _
    rw [ih,ih,ih]

private theorem step (t : ℕ) (p : ℤ) :
    state T C w (t+1) p = update T (fun d => state T C w t (p+move d))
      (fun d => C.comp w t (p+move d)) := by
  conv_lhs => unfold state;rw [nextt_succ,next_apply]
  let a := (search T C).nextt w t
  change update T (near (a (p-1)).2 (a p).2 (a (p+1)).2)
    (fun d => C.project (near (a (p-1)).1 (a p).1 (a (p+1)).1 d)) = _
  apply congrArg₂ (update T)
  · funext d
    fin_cases d <;> simp [near,move,state,a,sub_eq_add_neg]
  · funext d
    fin_cases d <;> simp [near,move,source,a,comp_apply,sub_eq_add_neg]

theorem same_slot {i j : T.Slot} (start : ∀ a, (T.start a).2 i = (T.start a).2 j)
    (tick : ∀ d, (T.step d).2 i = (T.step d).2 j) (t : ℕ) (p : ℤ) :
    (search T C).comp w t p i = (search T C).comp w t p j := by
  change finish ((state T C w t p).2.2 i) = finish ((state T C w t p).2.2 j)
  cases t with
  | zero =>
    change finish (reduce Empty.elim ((T.start _).2 i)) = finish (reduce Empty.elim ((T.start _).2 j))
    rw [start]
  | succ t => rw [step];simp only [update,tick]

/-- Slot reindexing commutes with the diagonal search. In particular
the result can be projected to a coarser set of names after the search. -/
theorem reindex {Y : Type} [Alphabet Y] (D : CArtTransducer α (T.Slot → Y))
    (σ : T.Slot → T.Slot) (g : X → Y)
    (start : ∀ a i, (T.start a).2 (σ i) = (T.start a).2 i)
    (tick : ∀ d i, (T.step d).2 (σ i) =
      ((T.step d).2 i).fill (fun j => .leaf (.inr (j.1,σ j.2))))
    (keys : ∀ t p i, g (C.comp w t p i) = D.comp w t p (σ i)) (t : ℕ) (p : ℤ) (i : T.Slot) :
    rename (Prod.map id g) ((search T C).comp w t p i) = (search T D).comp w t p (σ i) := by
  let G := Prod.map (id : Fin 2 → Fin 2) g
  suffices ∀ t p, (state T C w t p).1 = (state T D w t p).1 ∧
      (state T C w t p).2.1 = (state T D w t p).2.1 ∧
      ∀ i, relabel G ((state T C w t p).2.2 i) = (state T D w t p).2.2 (σ i) by
    exact (relabel_finish G _).trans (congrArg finish ((this t p).2.2 i))
  intro t p
  induction t generalizing p with
  | zero =>
    refine ⟨rfl,rfl,fun i => ?_⟩
    change relabel G (reduce Empty.elim ((T.start _).2 i)) = reduce Empty.elim ((T.start _).2 (σ i))
    rw [start]
    exact relabel_reduce G (fun j => j.elim) _
  | succ t ih =>
    have left (q) := (ih q).1
    have side (q) := (ih q).2.1
    rw [step,step]
    simp only [update,left,side]
    refine ⟨trivial,trivial,fun i => ?_⟩
    rw [tick,reduce_fill]
    apply relabel_reduce
    intro j
    simp only [Function.comp_apply]
    split
    · exact (ih _).2.2 _
    · rw [relabel_name,(ih _).2.2]
      simp only [G,Prod.map_apply,id_eq,keys]

section Labels

omit [Alphabet X]

variable (label : ℕ → ℤ → T.Slot → X) (data : ℕ → ℤ → memory T (budget T) X)
    (start : ∀ p, data 0 p = init T _ (word_to_config w p))
    (tick : ∀ t p, data (t+1) p = update T (fun d => data t (p+move d))
      (fun d => label t (p+move d)))

include start tick in
private theorem correct (t : ℕ) (p : ℤ) (inside : arrival t p < w.length) :
    (data t p).1 = (T.run w t p).1 ∧ (data t p).2.1 = decide (0 ≤ p) ∧
    ∀ i, Valid (Predecessor T w label t p) ((T.run w t p).2 i).close
      (distance T (dir (decide (0 ≤ p))) w t p i) ((data t p).2.2 i) := by
  induction t generalizing p with
  | zero =>
    rw [start]
    refine ⟨rfl,?_,fun i => good_reduce (f := Empty.elim) (d := Empty.elim)
      (fun j => j.elim) ((T.start (word_to_config w p)).2 i)⟩
    change (word_to_config w p).isSome = decide (0 ≤ p)
    unfold arrival at inside
    rw [word_to_config_apply]
    split_ifs <;> simp <;> omega
  | succ t ih =>
    let right := decide (0 ≤ p)
    let f := fun d => data t (p+move d)
    have prior (d) : arrival t (p+move d) ≤ arrival (t+1) p := by
      have := UnitRate.bounds d
      unfold arrival
      omega
    have valid (d) := ih (p+move d) ((prior d).trans_lt inside)
    have flag (d) : (f d).2.1 = decide (0 ≤ p+move d) := (valid d).2.1
    have same : (f 1).2.1 = right := by rw [flag];simp [move,right]
    have control : (fun d => (f d).1) = fun d => (row T w t p d).1 := by
      funext d;rw [at_dir];exact (valid d).1
    rw [tick]
    unfold f at flag same control
    simp only [update,control,same]
    refine ⟨rfl,rfl,fun i => ?_⟩
    rw [run_step,distance]
    apply good_reduce
    rintro ⟨d,j⟩
    simp only [at_dir]
    have before := (valid d).2.2 j
    by_cases eq : d = dir right
    · subst d
      have st := stay t p
      simp only [right,ite_true]
      rw [st.2] at before
      apply before.mono
      rintro x u ⟨s,q,l,lt,le,dist,ref,hit⟩
      exact ⟨s,q,l,by omega,le.trans (prior _),dist.trans st.1,ref,hit⟩
    · rw [ite_eq_right eq,ite_eq_right eq,flag]
      apply before.name
      intro h v hit fits
      exact ⟨t,p+move d,j,by omega,prior d,leave t p d eq,rfl,h,hit,fits⟩

include start tick in
/-- The labels in the mathematical recurrence need not be finite.
Only a finite observation of them will be carried by a machine. -/
theorem labelled_search {t : ℕ} {p : ℤ} {i : T.Slot} {v : Word β}
    (inside : arrival t p < w.length) (hit : Stored T w t p i v) :
    Solves (Predecessor T w label t p) v (finish ((data t p).2.2 i)) := by
  obtain ⟨h,hit,fits⟩ := hit
  exact ((correct T w label data start tick t p inside).2.2 i).finish hit fits
    (bound T _ w hit fits)

end Labels

/-- The letter block has length at most `2 * budget T + 1` independently
of the word, height, elapsed time, and the naming machine. -/
theorem search_spec {t : ℕ} {p : ℤ} {i : T.Slot} {v : Word β}
    (inside : arrival t p < w.length) (hit : Stored T w t p i v) :
    Solves (Earlier T C w t p) v ((search T C).comp w t p i) := by
  exact labelled_search T w (C.comp w) (state T C w) (fun _ => rfl)
    (step T C w) inside hit

omit [Alphabet X] in
theorem update_center {P : T.Slot → Prop} (tracks : T.Tracks P) {i : T.Slot} (ok : P i)
    (f : Fin 3 → memory T (budget T) X) (labels : Fin 3 → T.Slot → X) {x : Fin 2 × X}
    (link : (finish ((update T f labels).2.2 i)).1 = some x) :
    ∃ j, P j ∧ x = (0,labels 1 j) := by
  let g := fun j : Fin 3 × T.Slot =>
    let s := (f j.1).2.2 j.2
    if j.1 = dir (f 1).2.1 then s else
      name (skip (f 1).2.1 j.1 (f j.1).2.1,labels j.1 j.2) s
  let Q := fun z : Fin 2 × X => ∃ j, P j ∧ z = (0,labels 1 j)
  let s := fun d => (f d).1
  have marked (j : Fin 3 × T.Slot) (hj : j.1 = 1 ∧ P j.2) (b) :
      ∃ a, (g j).2.2 b = some a ∧ ∀ z, a.1 = some z → Q z := by
    obtain ⟨d,j⟩ := j
    obtain ⟨rfl,hj⟩ : d = 1 ∧ P j := hj
    have diff : (1 : Fin 3) ≠ dir (f 1).2.1 := by unfold dir;split <;> decide
    simp only [g,ite_eq_right diff,name,Option.some.injEq]
    refine ⟨_,rfl,fun z eq => ⟨j,hj,?_⟩⟩
    simpa [skip] using eq.symm
  obtain ⟨a,found,good⟩ := middle_first (tracks.step s i ok) g Q marked
    (Fin.last (budget T)) (middle_bound T s i)
  change (finish (reduce g ((T.step s).2 i))).1 = some x at link
  rw [finish,found,Option.getD_some] at link
  exact good x link

theorem search_center {P : T.Slot → Prop} (tracks : T.Tracks P) {i : T.Slot} (ok : P i)
    {t : ℕ} {x : Fin 2 × X} (link : ((search T C).comp w (t+1) 0 i).1 = some x) :
    ∃ j, P j ∧ x = (0,C.comp w t 0 j) := by
  change (finish ((state T C w (t+1) 0).2.2 i)).1 = some x at link
  rw [step] at link
  simpa [move] using update_center T tracks ok _ _ link

end CellularAutomata.UniformLocal.Diagonal
