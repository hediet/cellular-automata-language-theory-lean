import CellularAutomata.proofs.conditional.quantify
import CellularAutomata.proofs.conditional.qbfTree

/-! Sample exactly once per catalogue entry. The origin pin inserts the
new answer, and the rest of the answer track shifts one place right. -/

namespace CellularAutomata.Separation.Prenex
open Packed Query
noncomputable section

def emit (y : Word Bool) : Catalog := y.reverse.map some ++ [none]

def entries (ys : List (Word Bool)) : Catalog := ys.reverse.flatMap emit

theorem entries_length {b : ℕ} {ys : List (Word Bool)}
    (valid : ∀ y ∈ ys, y.length = b) : (entries ys).length = ys.length * (b+1) := by
  induction ys with
  | nil => simp [entries]
  | cons y ys ih =>
    have len := ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))
    rw [show entries (y :: ys) = entries ys ++ emit y by simp [entries],
      List.length_append, len, List.length_cons, Nat.succ_mul]
    simp [emit, valid y List.mem_cons_self]

variable (C : CA_rt Token)

private def Ready (w : Word Token) (t : ℕ) (s : Row) : Prop :=
  Matches C w w.length t s ∧ ∀ p : ℤ, (s p).origin = decide (p = 0)

private theorem skip {w : Word Token} {t : ℕ} {s : Row} (ok : Ready C w t s) (n : ℕ) :
    let r := run (repeatCode n (step C)) s
    Ready C w (t+n) r ∧ ∀ p, (r p).answer = (s p).answer := by
  induction n with
  | zero => exact ⟨ok, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨⟨matches', pin⟩, same⟩ := ih
    rw [repeat_succ_right, run_append]
    exact ⟨⟨advance C matches', fun p => (step_frame C _ p).1.trans (pin p)⟩,
      fun p => (step_frame C _ p).2.trans (same p)⟩

def capture : Code :=
  Logic.compute (accepting C) ++
    [fun l c _ => { c with answer := if c.origin then c.fresh else l.answer }]

private theorem insert {w : Word Token} {t : ℕ} {s : Row} (ok : Ready C w t s)
    (room : t < w.length) {xs : List Bool} (stored : Stores s 0 xs) :
    Ready C w t (run (capture C) s) ∧
    Stores (run (capture C) s) 0 (C.project (C.nextt w t 0) :: xs) := by
  obtain ⟨same, fresh⟩ := Logic.run_compute (accepting C) s
  rw [capture, run_append, run_cons, run_nil]
  refine ⟨⟨?_, fun p => (same.origin p).trans (ok.2 p)⟩, ?_⟩
  · intro p lo hi i bound
    exact ⟨(same.anchor _).trans (ok.1 p lo hi i bound).1,
      (same.data _).trans (ok.1 p lo hi i bound).2⟩
  · intro i hi
    cases i with
    | zero =>
      simp [tick, same.origin, ok.2, fresh, reads C (ok.1 0 (by omega) (by omega))]
    | succ i =>
      simpa [tick, same.origin, ok.2, same.answer, show (i : ℤ)+1 ≠ 0 by omega] using
        stored i (by simpa using hi)

def sampleCode (b : ℕ) := repeatCode (b+1) (step C) ++ capture C

private theorem collect (ordered : Ordered C) (b : ℕ) (code : Code) (h : Word Bool)
    (ys : List (Word Bool)) (valid : ∀ y ∈ ys, y.length = b)
    (post : Catalog) (s : Row)
    (tail : List Bool) (saved : Stores s 0 tail)
    (ok : Ready C (word b code h (entries ys ++ post)) ((body b code h).length-1) s) :
    let r := run (repeatCode ys.length (sampleCode C b)) s
    Ready C (word b code h (entries ys ++ post))
      ((body b code h).length-1+(entries ys).length) r ∧
      Stores r 0 (ys.map (fun y => eval code (y ++ h)) ++ tail) := by
  induction ys generalizing post with
  | nil => exact ⟨ok, saved⟩
  | cons y ys ih =>
    have hy := valid y List.mem_cons_self
    have more : entries (y :: ys) = entries ys ++ emit y := by simp [entries]
    rw [more, List.append_assoc] at ok
    obtain ⟨ready, stored⟩ := ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))
      (emit y ++ post) ok
    obtain ⟨next, same⟩ := skip C ready (b+1)
    have len : (emit y).length = b+1 := by simp [emit, hy]
    rw [← List.append_assoc, Nat.add_assoc,
      show (entries ys).length + (b+1) = (entries ys ++ emit y).length by
        rw [List.length_append, len]] at next
    have out := insert C next (by simp [word]; omega)
      (xs := ys.map (fun z => eval code (z ++ h)) ++ tail)
      (fun i hi => (same _).trans (stored i hi))
    rw [emit, ordered b code h y hy (entries ys) post] at out
    rw [more, List.length_cons, repeat_succ_right, run_append, sampleCode,
      run_append, List.map_cons]
    exact out

def traceCode (front back : List Slot) (b count : ℕ) : Code :=
  load C (front ++ back) ++ repeatCode (front.length-1) (step C) ++
    repeatCode count (sampleCode C b)

/-- One ordered trace for the whole table. The common input follows
the answers, with its first bit immediately after the last answer. -/
def vector (v b : ℕ) (code : Code) (ys : List (Word Bool)) : Code :=
  localOp (fun c => { c with answer := c.arg }) ::
    traceCode C (template v b code) (candidates (entries ys)) b ys.length

theorem vector_spec (ordered : Ordered C) (b : ℕ) (code : Code) (h : Word Bool)
    (ys : List (Word Bool)) (valid : ∀ y ∈ ys, y.length = b) :
    let result := run (vector C h.length b code ys) (start h)
    Stores result 0 (ys.map (fun y => eval code (y ++ h)) ++ false :: h) ∧
      ∀ p, (result p).origin = decide (p = 0) := by
  let front := template h.length b code
  let back := candidates (entries ys)
  let w := word b code h (entries ys)
  let initial := tick (localOp (fun c => { c with answer := c.arg })) (start h)
  have copy (i : ℕ) : (initial (i+1)).arg = h[i]?.getD false := by simp [initial, start]
  obtain ⟨kept, blocks⟩ := load_from C initial (front ++ back) h w (fun _ => rfl) copy
    (by simpa only [buffer_self] using render h.length b code (entries ys) h)
  have ready : Ready C w 0 (run (load C (front ++ back)) initial) :=
    ⟨fun p lo hi => blocks p (by simpa using lo) (by simpa using hi),
      fun p => load_origin C _ _ p⟩
  obtain ⟨ok, same⟩ := skip C ready (front.length-1)
  have len : front.length = (body b code h).length := by simp [front]
  rw [Nat.zero_add] at ok
  have saved : Stores (run (repeatCode (front.length-1) (step C))
      (run (load C (front ++ back)) initial)) 0 (false :: h) := by
    intro i hi
    rw [same, kept, zero_add]
    cases i with
    | zero => rfl
    | succ i => simp [initial, start, List.getElem?_eq_getElem (show i < h.length by simpa using hi)]
  obtain ⟨result, data⟩ := collect C ordered b code h ys valid [] _ _ saved
    (by rw [List.append_nil, ← len]; exact ok)
  rw [vector, run_cons, traceCode, run_append, run_append (load C _)]
  exact ⟨data, result.2⟩

/-- The coefficient of the old code is independent of the number of
records. This is the coefficient that gets squared in a power layer. -/
def expansion := 3 * (3 * width C + 2 + (step C).length)

theorem vector_length (v b : ℕ) (code : Code) (ys : List (Word Bool))
    (valid : ∀ y ∈ ys, y.length = b) :
    (vector C v b code ys).length + (step C).length =
      expansion C * code.length +
      (3 * width C + 2 + (step C).length) * (b + v + 2 + ys.length * (b+1)) +
      ys.length * (capture C).length + 1 := by
  simp only [vector, traceCode, List.length_cons, List.length_append, load_length,
    template_length, candidates_length, entries_length valid, repeat_length, sampleCode,
    expansion, show b+v+3*code.length+2-1 = b+v+3*code.length+1 by omega]
  ring

def layer (v b count : ℕ) (suffix : Catalog) (qs : List Bool) (code : Code) :=
  traceCode C (template v b code) (candidates suffix) b count ++ tree qs

def catalogue (b : ℕ) := entries (choices b)

@[simp] theorem catalogue_length (b : ℕ) : (catalogue b).length = 2^b * (b+1) := by
  rw [catalogue, entries_length (b := b) (fun _ hy => choice_length hy), choices_length]

theorem layer_spec (ordered : Ordered C) (v b : ℕ) (qs : List Bool) (len : qs.length = b)
    (code : Code) (h : Word Bool) :
    eval (layer C v b (2^b) (catalogue b) qs code) h = bind qs (eval code) (buffer v h) := by
  let front := template v b code
  let back := candidates (catalogue b)
  let w := word b code (buffer v h) (catalogue b)
  have init : Ready C w 0 (run (load C (front ++ back)) (start h)) := by
    have blocks := (load_spec C _ _ _ (render v b code (catalogue b) h)).2
    exact ⟨fun p lo hi => blocks p (by simpa [w] using lo) (by simpa [w] using hi),
      load_pin C _ _⟩
  have ready := (skip C init (front.length-1)).1
  rw [Nat.zero_add, show front.length = (body b code (buffer v h)).length by simp [front]] at ready
  have recorded := collect C ordered b code (buffer v h) (choices b)
    (fun _ hy => choice_length hy) [] _ [] (by simp [Stores])
    (by rw [List.append_nil]; exact ready)
  rw [eval, layer, run_append]
  apply tree_spec
  rw [len, traceCode, run_append, run_append (load C _)]
  rw [choices_length, show (body b code (buffer v h)).length = front.length by simp [front]]
    at recorded
  simpa only [List.append_nil] using recorded.2

end
end CellularAutomata.Separation.Prenex
