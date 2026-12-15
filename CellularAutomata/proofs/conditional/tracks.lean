import CellularAutomata.proofs.conditional.array

/-!
# Fixed-track Boolean macros

Shift a copy, not the source track. Conjunctions of probes can then
be ORed in parallel at every position without changing any source bit.
All distances and all truth-table rows will be constants of one machine.
-/

namespace CellularAutomata.Separation

def pull (forward : Bool) : Op := fun l c r =>
  { c with scratch := if forward then r.scratch else l.scratch }

def fetch (read : Cell → Bool) (offset : ℤ) : Code :=
  localOp (fun c => { c with scratch := read c }) ::
    match offset with
    | .ofNat n => List.replicate n (pull true)
    | .negSucc n => List.replicate (n+1) (pull false)

private theorem pulled (s : Row) (dir : Bool) (n : ℕ) (p : ℤ) :
    run (List.replicate n (pull dir)) s p =
      { s p with scratch := (s (if dir then p+n else p-n)).scratch } := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', run_append, run_cons, run_nil]
    simp only [tick, pull, ih]
    cases dir
    · simp only [Bool.false_eq_true, if_false, show p-1-n = p-↑(n+1) by omega]
    · simp only [if_true, show p+1+n = p+↑(n+1) by omega]

theorem run_fetch (read : Cell → Bool) (offset : ℤ) (s : Row) (p : ℤ) :
    run (fetch read offset) s p = { s p with scratch := read (s (p+offset)) } := by
  cases offset with
  | ofNat n => simp [fetch, pulled]
  | negSucc n => simp [fetch, pulled, Int.negSucc_eq, sub_eq_add_neg]

namespace Logic

inductive Probe where
  | anchor (offset : ℤ)
  | data (offset : ℤ)

def value (s : Row) (p : ℤ) : Probe → Bool
  | .anchor d => (s (p+d)).anchor
  | .data d => (s (p+d)).data

abbrev Table := List (List Probe)

def lookup (table : Table) (s : Row) (p : ℤ) : Bool :=
  table.any (fun row => row.all (value s p))

structure Preserved (s r : Row) : Prop where
  anchor : ∀ p, (r p).anchor = (s p).anchor
  data : ∀ p, (r p).data = (s p).data
  answer : ∀ p, (r p).answer = (s p).answer
  origin : ∀ p, (r p).origin = (s p).origin

private theorem Preserved.value_eq {s r : Row} (h : Preserved s r) (p : ℤ) :
    value r p = value s p := by
  funext test
  cases test with
  | anchor d => exact h.anchor _
  | data d => exact h.data _

private def probe : Probe → Code
  | .anchor d => fetch Cell.anchor d
  | .data d => fetch Cell.data d

private theorem run_probe (test : Probe) (s : Row) (p : ℤ) :
    run (probe test) s p = { s p with scratch := value s p test } := by
  cases test <;> exact run_fetch _ _ _ _

private def addLiteral (test : Probe) : Code :=
  probe test ++ [localOp fun c => { c with term := c.term && c.scratch }]

private def conjunction (tests : List Probe) : Code :=
  localOp (fun c => { c with term := true }) :: tests.flatMap addLiteral

private theorem run_conjunction (tests : List Probe) (s : Row) :
    let r := run (conjunction tests) s
    Preserved s r ∧ (∀ p, (r p).fresh = (s p).fresh) ∧
      ∀ p, (r p).term = tests.all (value s p) := by
  induction tests using List.reverseRecOn with
  | nil => exact ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩
  | append_singleton tests test ih =>
    have more : conjunction (tests ++ [test]) = conjunction tests ++ addLiteral test := by
      simp [conjunction, List.flatMap_append]
    rw [more, addLiteral, run_append, run_append, run_cons, run_nil]
    obtain ⟨same, fresh, term⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> intro p <;> simp only [local_tick, run_probe]
      · exact same.anchor p
      · exact same.data p
      · exact same.answer p
      · exact same.origin p
    · intro p
      simp only [local_tick, run_probe, fresh]
    · intro p
      simp [run_probe, term, same.value_eq]

private def addRow (tests : List Probe) : Code :=
  conjunction tests ++ [localOp fun c => { c with fresh := c.fresh || c.term }]

def compute (table : Table) : Code :=
  localOp (fun c => { c with fresh := false }) :: table.flatMap addRow

/-- A row probing both tracks in opposite directions uses every gate.
The two probes account for two occurrences of the same AND instruction. -/
def gates : Code := compute [[.anchor (-1), .data 1]]

private theorem literal_subset (test : Probe) : addLiteral test ⊆ gates := by
  have gate (i : Fin 9) : gates.get i ∈ gates := List.get_mem _ _
  have shift (dir : Bool) (n : ℕ) : List.replicate n (pull dir) ⊆ gates := by
    apply List.replicate_subset.mpr
    right
    cases dir
    · exact gate 3
    · exact gate 6
  apply List.append_subset.mpr
  constructor
  · show probe test ⊆ gates
    cases test with
    | anchor d => exact List.cons_subset.mpr ⟨gate 2, by cases d <;> exact shift _ _⟩
    | data d => exact List.cons_subset.mpr ⟨gate 5, by cases d <;> exact shift _ _⟩
  · exact List.cons_subset.mpr ⟨gate 4, List.nil_subset _⟩

theorem compute_subset (table : Table) : compute table ⊆ gates := by
  intro op used
  rcases List.mem_cons.mp used with rfl | row
  · exact List.mem_cons_self
  obtain ⟨tests, _, member⟩ := List.mem_flatMap.mp row
  rcases List.mem_append.mp member with clause | finish
  · rcases List.mem_cons.mp clause with rfl | literal
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨test, _, h⟩ := List.mem_flatMap.mp literal
    exact literal_subset test h
  · unfold gates compute
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨_, List.mem_cons_self, List.mem_append_right _ finish⟩)

theorem run_compute (table : Table) (s : Row) :
    let r := run (compute table) s
    Preserved s r ∧ ∀ p, (r p).fresh = lookup table s p := by
  induction table using List.reverseRecOn with
  | nil => exact ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
  | append_singleton rows tests ih =>
    have more : compute (rows ++ [tests]) = compute rows ++ addRow tests := by
      simp [compute, List.flatMap_append]
    rw [more, addRow, run_append, run_append, run_cons, run_nil]
    obtain ⟨same, result⟩ := ih
    obtain ⟨unchanged, fresh, term⟩ := run_conjunction tests (run (compute rows) s)
    constructor
    · exact ⟨fun p => (unchanged.anchor p).trans (same.anchor p),
        fun p => (unchanged.data p).trans (same.data p),
        fun p => (unchanged.answer p).trans (same.answer p),
        fun p => (unchanged.origin p).trans (same.origin p)⟩
    · intro p
      simp only [local_tick, fresh, term, result, same.value_eq]
      simp [lookup]

end Logic
end CellularAutomata.Separation
