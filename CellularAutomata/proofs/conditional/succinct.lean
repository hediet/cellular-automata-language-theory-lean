import CellularAutomata.proofs.conditional.walsh
import CellularAutomata.proofs.conditional.cuts

/-!
# Constant factors in the truth-table budget do not matter

Two strips can run in parallel. At column `j`, the bit at `j-1` selects
one of their answers at `j-1` exactly one tick later. Thus doubling the
table size costs no extra initial delay, at the price of a larger fixed
state alphabet. This is a statement about strips with arbitrary walls,
not about the real-time cost of preparing the walls.
-/

namespace CellularAutomata.Separation.Strip

/-- The counting tests themselves fit their exact deadlines, unconditionally. -/
theorem Walsh.lookup (b : ℕ) (f : Lookup.Table b) :
    ∃ wall, Realizes Walsh.decoder wall (b+1+3*(5*2^b-3)+2) (b+1) (Lookup.test f) := by
  apply Walsh.realizes
  have := Nat.two_pow_pos b
  rw [pow_succ]
  omega

namespace Pair

private structure Cell (A B : Type) where
  first : A
  second : B
  bit : Bool
  mode : Option Bool
  selected : Bool
  deriving DecidableEq, Inhabited, Fintype

private abbrev Device := CellAutomaton Bool Bool
private abbrev Wall (D : Device) := Trace (D.Q × D.Q)

variable (D E : Device)

private def read (s : Cell D.Q E.Q) : Bool :=
  match s.mode with
  | some false => D.project s.first
  | some true => E.project s.second
  | none => s.selected

private def combine : Device where
  Q := Cell D.Q E.Q
  embed x := ⟨D.embed x, E.embed x, x, none, false⟩
  δ l c r := ⟨D.δ l.first c.first r.first, E.δ l.second c.second r.second, r.bit, c.mode,
    if c.bit then E.project c.second else D.project c.first⟩
  project := read D E

variable (left : Wall D) (right : Wall E) (mode : Option Bool)

private def parallel : Wall (combine D E) := fun t =>
  (⟨(left t).1, (right t).1, false, mode, false⟩,
   ⟨(left t).2, (right t).2, false, mode, false⟩)

variable {r : ℕ} (x : Fin r → Bool)

private def site (t : ℕ) (j : Fin r) : Cell D.Q E.Q :=
  row (combine D E).δ (parallel D E left right mode) ((combine D E).embed ∘ x) t j

private theorem first (t : ℕ) (j : Fin r) :
    (site D E left right mode x t j).first = row D.δ left (D.embed ∘ x) t j :=
  row_map (rule := (combine D E).δ) (wall := parallel D E left right mode)
    (initial := (combine D E).embed ∘ x) Cell.first
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) t j

private theorem second (t : ℕ) (j : Fin r) :
    (site D E left right mode x t j).second = row E.δ right (E.embed ∘ x) t j :=
  row_map (rule := (combine D E).δ) (wall := parallel D E left right mode)
    (initial := (combine D E).embed ∘ x) Cell.second
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) t j

private theorem bit (t : ℕ) (j : Fin r) : (site D E left right mode x t j).bit = x j := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

private theorem control (t : ℕ) (j : Fin r) (arrived : j.val < t) :
    (site D E left right mode x t j).mode = mode := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    show (extend (parallel D E left right mode t)
      (site D E left right mode x t) j.succ.castSucc).mode = mode
    rw [neighbor]
    split
    · exact ih _ (by simp; omega)
    · rfl

variable {D E} {N b : ℕ} {f : Word Bool → Bool}

private theorem keep_left (pos : 0 < N) (real : ∃ wall, Realizes D wall N b f) (E : Device) :
    ∃ wall, Realizes (combine D E) wall N b f := by
  obtain ⟨wall, ok⟩ := real
  let unused : Wall E := fun _ => default
  refine ⟨parallel D E wall unused (some false), ?_⟩
  intro r stream j full
  show read D E (site D E wall unused (some false) stream (N+j.val) j) = _
  rw [read, control _ _ _ _ _ _ _ _ (by omega), first]
  exact ok stream j full

private theorem keep_right (pos : 0 < N) (real : ∃ wall, Realizes E wall N b f) (D : Device) :
    ∃ wall, Realizes (combine D E) wall N b f := by
  obtain ⟨wall, ok⟩ := real
  let unused : Wall D := fun _ => default
  refine ⟨parallel D E unused wall (some true), ?_⟩
  intro r stream j full
  show read D E (site D E unused wall (some true) stream (N+j.val) j) = _
  rw [read, control _ _ _ _ _ _ _ _ (by omega), second]
  exact ok stream j full

private theorem select (pos : 0 < N)
    (casesBit : ∀ a, ∃ wall, Realizes D wall N b (fun y => f (a :: y))) :
    ∃ wall, Realizes (combine D D) wall N (b+1) f := by
  obtain ⟨u, lo⟩ := casesBit false
  obtain ⟨v, hi⟩ := casesBit true
  refine ⟨parallel D D u v none, ?_⟩
  intro r stream j full
  let i : Fin r := ⟨j.val-1, by omega⟩
  have index : j.val = i.val+1 := by simp only [i]; omega
  have latest : Query.window (b+1) (List.ofFn stream) j.val =
      stream i :: Query.window b (List.ofFn stream) i.val := by
    rw [Query.window, index, List.take_succ_eq_append_getElem
      (show i.val < (List.ofFn stream).length by simp),
      List.reverse_append, List.getElem_ofFn]
    rfl
  show read D D (site D D u v none stream (N+j.val) j) = _
  rw [read, control _ _ _ _ _ _ _ _ (by omega), latest, show N+j.val = N+i.val+1 by omega]
  let prev := extend (parallel D D u v none (N+i.val))
    (site D D u v none stream (N+i.val)) j.succ.castSucc
  show (if prev.bit then D.project prev.second else D.project prev.first) = _
  unfold prev
  rw [neighbor, dite_eq_left (by omega), bit, first, second]
  have ready : b ≤ i.val := by omega
  cases h : stream i with
  | false => exact lo stream i ready
  | true => exact hi stream i ready

private theorem scaled (k : ℕ) :
    ∃ D : Device, ∀ (N b : ℕ), 0 < N → 7*2^b ≤ 2^k*(N+6) →
      ∀ f : Word Bool → Bool, ∃ wall, Realizes D wall N b f := by
  induction k with
  | zero =>
    refine ⟨Walsh.decoder, ?_⟩
    intro N b _ room f
    exact Walsh.realizes b f (by simp at room; omega)
  | succ k ih =>
    obtain ⟨D, covers⟩ := ih
    refine ⟨combine D D, ?_⟩
    intro N b pos room f
    cases b with
    | zero =>
      have enough := Nat.le_mul_of_pos_left (N+6) (Nat.two_pow_pos k)
      exact keep_left pos (covers N 0 pos (by simp; omega) f) D
    | succ b =>
      have less : 7*2^b ≤ 2^k*(N+6) := by
        rw [pow_succ, pow_succ, Nat.mul_right_comm (2^k), ← Nat.mul_assoc] at room
        omega
      exact select pos (fun a => covers N b pos less _)

end Pair

/-- For every fixed table-to-delay ratio a single finite device suffices. -/
theorem tables (K : ℕ) :
    ∃ D : CellAutomaton Bool Bool, ∀ (N b : ℕ), 0 < N → 2^b ≤ K*N →
      ∀ f : Word Bool → Bool, ∃ wall, Realizes D wall N b f := by
  obtain ⟨D, covers⟩ := Pair.scaled (7*K)
  refine ⟨D, ?_⟩
  intro N b pos room
  apply covers N b pos
  calc
    7*2^b ≤ 7*(K*N) := Nat.mul_le_mul_left _ room
    _ = (7*K)*N := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self.le (by omega)

def Succinct (D : CellAutomaton Bool Bool) (K : ℕ) : Prop :=
  ∀ (b : ℕ) (code : Code) (h : Word Bool),
    let N := b+h.length+3*code.length+2
    K*N < 2^b → ∃ wall, Realizes D wall N b (fun y => eval code (y ++ h))

/-- Removing *all* programs whose tables fit a fixed multiple of the
available delay leaves the existence problem unchanged. -/
theorem universal_iff_succinct (K : ℕ) :
    (∃ D, Universal D) ↔ ∃ D, Succinct D K := by
  constructor
  · rintro ⟨D, all⟩
    exact ⟨D, fun b code h _ => all b code h⟩
  · rintro ⟨D, short⟩
    obtain ⟨E, lookup⟩ := tables K
    refine ⟨Pair.combine D E, ?_⟩
    intro b code h
    let N := b+h.length+3*code.length+2
    have pos : 0 < N := by simp [N]
    rcases lt_or_ge (K*N) (2^b) with hard | easy
    · exact Pair.keep_left pos (short b code h hard) E
    · exact Pair.keep_right pos (lookup N b pos easy _) D

end CellularAutomata.Separation.Strip
