import CellularAutomata.proofs.advice_theory.chunks.mount

/-!
# Selecting jobs without skipping the trunk updates

Only selected jobs have a script and an output. The instruction
tape still advances each shared trunk at every deadline.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

def pick (P : ℕ → Prop) [DecidablePred P] (t : ℕ) : List (Subtype P) :=
  if h : P t then [⟨t,h⟩] else []

abbrev jobs (P : ℕ → Prop) [DecidablePred P] := rows series (pick P)

def Selected (P : ℕ → Prop) [DecidablePred P] :=
  Meter series fun t => (pick P t).length

namespace Selected

variable {P : ℕ → Prop} [DecidablePred P] {A B I S X Y Q O : Type}

theorem cutoff {d : ℕ → ℕ} (meter : Meter series d) (c : ℕ) :
    Selected (fun t => c ≤ d t) := by
  refine (((meter.add (meter.const 1)).sub (meter.const c)).min (meter.const 1)).units.congr
    fun t => ?_
  by_cases yes : c ≤ d t
  · simp [pick,yes,show min (d t+1-c) 1 = 1 by omega]
  simp [pick,yes,show d t+1-c = 0 by omega]

theorem bound {b : ℕ} {t : Subtype P} (ht : t ∈ jobs P b) : t.val+1 ≤ 4*b := by
  obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp ht
  have := List.mem_range.mp hj
  unfold pick at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    dsimp; omega
  contradiction

theorem restrict [Alphabet A] (h : Selected P) {f : ℕ → Word A} (data : Frames series f) :
    Frames (jobs P) fun t => f t.val := by
  refine data.scatter h (data.fits.mono ?_) ?_
  · intro t
    unfold pick
    split <;> simp
  intro t i hi
  unfold pick at hi
  split at hi
  · obtain rfl := List.mem_singleton.mp hi
    rfl
  contradiction

theorem meter (h : Selected P) {d : ℕ → ℕ} (data : Meter series d) :
    Meter (jobs P) fun t => d t.val :=
  h.restrict data.units

theorem extend [Alphabet A] (h : Selected P) {f : Subtype P → Word A}
    (data : Frames (jobs P) f) :
    Frames series fun t => if hp : P t then f ⟨t,hp⟩ else [] := by
  refine (data.join h).congr fun t => ?_
  unfold pick
  split <;> simp

theorem splitBy [Alphabet A] (h : Selected P) {f : ℕ → A}
    (data : Items (jobs P) fun t => f t.val) (a : A) :
    Selected (fun t => P t ∧ f t = a) := by
  refine (h.extend (data.frame.filterMap fun v => if v = a then some () else none)).congr ?_
  intro t
  by_cases yes : P t <;> by_cases eq : f t = a <;> simp [pick,yes,eq]

theorem assemble [Alphabet A] [Alphabet B] (h : Selected P) (f : ℕ → A)
    (g : ℕ → Word B)
    (each : ∀ a, Selected (fun t => P t ∧ f t = a) ∧
      Frames (jobs (fun t => P t ∧ f t = a)) (fun t => g t.val)) :
    Frames series fun t => if P t then g t else [] := by
  have parts (s : Finset A) : Frames series fun t => if P t ∧ f t ∈ s then g t else [] := by
    induction s using Finset.induction_on with
    | empty => simpa using (show Meter series _ from h).units.const ([] : Word B)
    | @insert a s ha ih =>
      obtain ⟨use,data⟩ := each a
      refine ((use.extend data).append ih).congr ?_
      intro t
      by_cases yes : P t <;> by_cases eq : f t = a <;> simp [yes,eq,ha]
  simpa using parts Finset.univ

def program (p : Subtype P → Script A) (t : ℕ) :=
  if hp : P t then p ⟨t,hp⟩ else .write []

theorem printed [Alphabet A] (h : Selected P) {p : Subtype P → Script A}
    (pr : Printed (jobs P) p) : Printed series (program p) := by
  intro m i
  refine (h.extend (pr m i)).congr fun t => ?_
  unfold program
  split <;> rfl

theorem depth {p : Subtype P → Script A} {m : ℕ} (fit : ∀ t, (p t).depth ≤ m) (t : ℕ) :
    (program p t).depth ≤ m := by
  unfold program
  split
  · apply fit
  exact Nat.zero_le _

variable [Alphabet I] [Alphabet A] {e : Edges I B} {p : Subtype P → Script A}

theorem probe [Alphabet O] (h : Selected P) (plan : e.Ledger) (a : A) (m : ℕ)
    (pr : Printed (jobs P) p) (fit : ∀ t, (p t).depth ≤ m) (C : CArtTransducer A O) :
    Printable fun b => (jobs P b).flatMap fun t =>
      ((p t).visit (base a e t.val)).2.map (Endpoints.answer C) := by
  refine (plan.probe a m (h.printed pr) (depth fit) C).congr fun b => ?_
  rw [jobs,rows,List.flatMap_assoc]
  apply List.flatMap_congr
  intro t _
  unfold Edges.queries program pick
  split <;> simp [base,Script.visit]

set_option synthInstance.maxSize 4096 in
theorem panels [Alphabet S] [Alphabet X] [Alphabet Y] [Alphabet Q] [Alphabet O]
    (h : Selected P) (plan : e.Ledger) (a : A) (m : ℕ)
    (pr : Printed (jobs P) p) (fit : ∀ t, (p t).depth ≤ m)
    (F : Pipe A S X) (d : Trace X) (sig : Signal d) (M : Panel (Option X) Y Q O)
    {init : Subtype P → Word Q} (q : Frames (jobs P) init) {out : Subtype P → Word O} (k : ℕ)
    (pad : Q) (idle : ∀ n T, M.Runs (fun _ => List.replicate n none) (List.replicate n pad) T [])
    (ok : ∀ b t, t.val+1 ≤ 4*b →
      Mount.Runs F d M (k*(b+1)) (p t) (base a e t.val) (init t) (out t)) :
    Printable fun b => (jobs P b).flatMap out := by
  let answer (t) := (pick P t).flatMap out
  have first := (plan.offsets.add (plan.offsets.const 1)).fill pad
  have go : Printable fun b => (series b).flatMap answer := by
    refine plan.panels a m (h.printed pr) (depth fit) F d sig M
      (first.append (h.extend q)) k ?_
    intro b t ht
    have le := List.mem_range.mp ht
    have body : Mount.Runs F d M (k*(b+1)) (program p t) (base a e t)
        (if hp : P t then init ⟨t,hp⟩ else []) (answer t) := by
      unfold program answer pick
      split
      next hp => simpa using ok b ⟨t,hp⟩ (by dsimp;omega)
      exact Panel.Runs.blank _ _
    unfold Mount.Runs Taps.showRow at body
    unfold Edges.planRow Taps.showRow
    simpa only [List.map_append,List.map_replicate,Option.map_none,List.nil_append] using
      (idle (e.advanceBy (t+1)+1) _).append body
  exact go.congr fun _ => List.flatMap_assoc.symm

end Selected
end CellularAutomata.Advice.Unary
