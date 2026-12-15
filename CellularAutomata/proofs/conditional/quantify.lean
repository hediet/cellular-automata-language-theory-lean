import CellularAutomata.proofs.conditional.simulate

/-!
# Self-application without an assumed interpreter

Once the real-time searcher C is fixed, hardwire *that same machine*
into the finite substitution tables. A parent program takes a compact
assignment, fills holes in its child's input and runs one trace of C.
Its length has a fixed multiplier, independent of the block size.
-/

namespace CellularAutomata.Separation

/-- The old assignment occupies v slots. Missing bits are false. -/
def buffer : ℕ → Word Bool → Word Bool
  | 0, _ => []
  | v+1, h => h[0]?.getD false :: buffer v h.tail

@[simp] theorem buffer_length (v : ℕ) (h : Word Bool) : (buffer v h).length = v := by
  induction v generalizing h <;> simp [buffer, *]

theorem buffer_self (h : Word Bool) : buffer h.length h = h := by
  induction h <;> simp [buffer, *]

theorem buffer_bit {i v : ℕ} (lt : i < v) (h : Word Bool) :
    (buffer v h)[i]?.getD false = h[i]?.getD false := by
  induction v generalizing h i with
  | zero => omega
  | succ v ih =>
    cases i with
    | zero => rfl
    | succ i => exact (ih (by omega) h.tail).trans (by rw [List.getElem?_tail])

namespace Packed
open Query
noncomputable section

private def literals (w : Word Token) := (w.map some).map Slot.fixed

def template (v b : ℕ) (code : Code) : List Slot :=
  literals (leader b) ++ List.replicate v Slot.hole ++ literals (script code)

def candidates (suffix : Catalog) := literals (suffix.map Token.send)

@[simp] theorem template_length (v b : ℕ) (code : Code) :
    (template v b code).length = b+v+3*code.length+2 := by
  simp [template, literals]; omega

@[simp] theorem candidates_length (suffix : Catalog) :
    (candidates suffix).length = suffix.length := by simp [candidates, literals]

private theorem fill_holes (v : ℕ) (h : Word Bool) (rest : Word Token) :
    Slot.fill (List.replicate v Slot.hole ++ literals rest) h =
      ((buffer v h).map given ++ rest).map some := by
  induction v generalizing h with
  | zero =>
    have eq := Slot.fill_fixed (rest.map some) [] h
    simpa [literals, buffer, Slot.fill] using eq
  | succ v ih =>
    rw [List.replicate_succ, List.cons_append, Slot.fill, Slot.rest, Slot.read, ih, buffer]
    rfl

/-- With one hole per input bit and no observation tail, the simulator
returns exactly the endpoint answer. -/
theorem simulate_input (C : CA_rt Token) (h : Word Bool) (positive : 0 < h.length) :
    eval (simulate C (List.replicate h.length Slot.hole) []) h = C.accepts (h.map given) := by
  have render : Slot.fill (List.replicate h.length Slot.hole ++ []) h =
      (h.map given).map some := by
    simpa only [literals, List.map_nil, List.append_nil, buffer_self] using fill_holes h.length h []
  rw [Bool.eq_iff_iff, simulate_spec _ _ _ _ _ (by simpa using positive) render]
  simp only [Hits, List.length_replicate, List.length_nil, Nat.zero_add, Nat.lt_one_iff,
    exists_eq_left, Nat.add_zero]
  show _ ↔ C.project (C.nextt (h.map given) ((h.map given).length-1) 0) = true
  rw [List.length_map]

theorem render (v b : ℕ) (code : Code) (suffix : Catalog) (h : Word Bool) :
    Slot.fill (template v b code ++ candidates suffix) h =
      (word b code (buffer v h) suffix).map some := by
  have combine (u w : Word Token) : literals u ++ literals w = literals (u ++ w) := by
    simp [literals]
  rw [template, candidates, List.append_assoc, combine, List.append_assoc,
    show literals (leader b) = ((leader b).map some).map Slot.fixed by rfl,
    Slot.fill_fixed, fill_holes]
  simp [word, body, List.append_assoc]

/-- Variable count, block size, and the already constructed catalogue. -/
abbrev Params := ℕ × ℕ × Catalog

variable (C : CA_rt Token)

def quantify (params : Params) (code : Code) :=
  simulate C (template params.1 params.2.1 code) (candidates params.2.2)

theorem quantify_spec (search : Search C) (v b : ℕ) (code : Code) (h : Word Bool) :
    eval (quantify C (v,b,catalog b) code) h = true ↔
      ∃ y : Word Bool, y.length = b ∧ eval code (y ++ buffer v h) = true := by
  rw [quantify, simulate_spec C _ _ _ _ (by simp) (render v b code (catalog b) h)]
  simpa only [template_length, candidates_length, body_length, buffer_length] using
    search b code (buffer v h)

private theorem script_pass : Pass script := by
  have spaced : Pass Skew.spaced := Pass.substitute (fun op => [op, idle])
  exact ((Pass.size.add (Pass.number 1)).replicate (Token.fixed {} idle)).append
    (spaced.map (Token.fixed {}))

theorem layout_pass : Pass (fun z : Params × Code =>
    (template z.1.1 z.1.2.1 z.2, candidates z.1.2.2)) := by
  have start : Pass leader := by
    have prepend := (Pass.constant [Token.fixed { origin := true } idle]).append
      (Pass.copies Token.request)
    exact prepend
  have literal : Pass literals := (Pass.identity.map some).map Slot.fixed
  have front : Pass (fun z : Params × Code => template z.1.1 z.1.2.1 z.2) :=
    (((((Pass.first.thenDo Pass.second).thenDo Pass.first).thenDo start).thenDo literal).append
      ((Pass.first.thenDo Pass.first).replicate Slot.hole)).append
        ((Pass.second.thenDo script_pass).thenDo literal)
  have back : Pass (fun z : Params × Code => candidates z.1.2.2) :=
    (((Pass.first.thenDo Pass.second).thenDo Pass.second).map Token.send).thenDo literal
  exact front.pair back

theorem quantify_pass : Pass (fun z : Params × Code => quantify C z.1 z.2) :=
  layout_pass.thenDo (simulate_pass C)

def overhead (p : Params) := p.1 + p.2.1 + p.2.2.length + 2

def multiplier := 3 * factor C + 1

theorem quantify_length (p : Params) (code : Code) :
    (quantify C p code).length + overhead p ≤ multiplier C * (code.length + overhead p) := by
  have cost := simulate_length C (template p.1 p.2.1 code) (candidates p.2.2) (by simp)
  rw [template_length, candidates_length] at cost
  calc
    _ ≤ (p.2.1+p.1+3*code.length+2+p.2.2.length)*factor C + overhead p :=
      Nat.add_le_add_right cost _
    _ ≤ (3*(code.length+overhead p))*factor C + (code.length+overhead p) := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_right
        unfold overhead; omega
      · omega
    _ = _ := by unfold multiplier; ring

theorem iterate_length (p : Params) (code : Code) (i : ℕ) :
    ((quantify C p)^[i] code).length + overhead p ≤
      (multiplier C)^i * (code.length + overhead p) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.pow_succ', Nat.mul_assoc]
    exact (quantify_length C p _).trans (Nat.mul_le_mul_left _ ih)

end
end Packed
end CellularAutomata.Separation
