import CellularAutomata.proofs.conditional.qbfTree
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation

/-! Compile a polynomial-time update of the front of an answer stream.
Only the register prefix is copied into the wire workspace. The remaining
answers are shifted past the consumed prefix, never fetched by absolute
address. Thus the price of an update is independent of the tail length. -/

namespace CellularAutomata.Separation.Orbit.Registers
open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM

abbrev Gate := Boolean.Op × List ℕ

structure Frame (s : Row) (xs : List Bool) : Prop where
  pin : ∀ p, (s p).origin = decide (p = 0)
  store : Prenex.Stores s 0 xs

private structure Wires (s : Row) (xs : List Bool) : Prop where
  pin : ∀ p, (s p).origin = decide (p = 0)
  data : ∀ i : ℕ, ∀ hi : i < xs.length, (s i).data = xs[i]

private def readWire (n i : ℕ) (output : Bool) : Code :=
  if i < n then fetch Cell.data (if output then (i : ℤ) else -↑(n-i))
  else [localOp fun c => { c with scratch := false }]

private theorem read_spec {s : Row} {xs : List Bool} (ok : Wires s xs)
    (i : ℕ) (output : Bool) (p : ℤ) :
    run (readWire xs.length i output) s p =
      { s p with scratch := if i < xs.length then
        (s (p + (if output then (i : ℤ) else -↑(xs.length-i)))).data else false } ∧
    (run (readWire xs.length i output) s (if output then 0 else ↑xs.length)).scratch =
      xs.getD i false := by
  by_cases hi : i < xs.length
  · have addr : (if output then 0 else (xs.length : ℤ)) +
        (if output then (i : ℤ) else -↑(xs.length-i)) = i := by
      cases output <;> simp; omega
    simp only [readWire, ite_eq_left hi, run_fetch, addr, ok.data i hi, List.getD_eq_getElem _ _ hi,
      and_self]
  · simp [readWire, hi]

private def applyOp (op : Boolean.Op) (a b : Bool) : Bool :=
  match op with
  | .const bit => bit
  | .not => !a
  | .and => a && b
  | .or => a || b

private def gate (n : ℕ) (g : Gate) : Code :=
  readWire n (g.2.getD 0 n) false ++
  [localOp fun c => { c with term := c.scratch }] ++
  readWire n (g.2.getD 1 n) false ++
  [localOp fun c => { c with fresh := applyOp g.1 c.term c.scratch }] ++
  fetch Cell.origin (-↑n) ++
  [localOp fun c => { c with data := if c.scratch then c.fresh else c.data }]

private theorem argument (xs : List Bool) (args : List ℕ) (i : ℕ) :
    xs.getD (args.getD i xs.length) false = args[i]?.elim false (xs.getD · false) := by
  rw [List.getD_eq_getElem?_getD (l := args)]
  cases args[i]? <;> simp

private theorem gate_spec {xs : List Bool} {s : Row} (ok : Wires s xs) (g : Gate) :
    Wires (run (gate xs.length g) s) (evalCodeStep Boolean.interpretation false (xs,g)) ∧
      ∀ p, (run (gate xs.length g) s p).answer = (s p).answer := by
  let first := run (readWire xs.length (g.2.getD 0 xs.length) false) s
  let saved := tick (localOp fun c => { c with term := c.scratch }) first
  have left := read_spec ok (g.2.getD 0 xs.length) false
  have same : Wires saved xs := by
    constructor
    · intro p; simp only [saved, local_tick, first, (left p).1, ok.pin]
    · intro i hi; simp only [saved, local_tick, first, (left i).1, ok.data i hi]
  have right := read_spec same (g.2.getD 1 xs.length) false
  let pair := run (readWire xs.length (g.2.getD 1 xs.length) false) saved
  have pin (p : ℤ) : (pair p).origin = decide (p = 0) := by
    simp only [pair, (right p).1, same.pin]
  have out : applyOp g.1 (pair xs.length).term (pair xs.length).scratch =
      Boolean.interpretation g.1 (fun a => g.2[a.val]?.elim false (xs.getD · false)) := by
    have a : (pair xs.length).term = xs.getD (g.2.getD 0 xs.length) false := by
      simp only [pair, (right _).1, saved, local_tick]
      exact (left 0).2
    have b : (pair xs.length).scratch = xs.getD (g.2.getD 1 xs.length) false := (right 0).2
    rw [a, b, argument, argument]
    obtain ⟨op, args⟩ := g
    cases op <;> rfl
  have result (p : ℤ) : run (gate xs.length g) s p =
      { pair p with fresh := applyOp g.1 (pair p).term (pair p).scratch
                    scratch := decide (p + -↑xs.length = 0)
                    data := if p + -↑xs.length = 0 then applyOp g.1 (pair p).term (pair p).scratch
                      else (pair p).data } := by
    simp only [gate, run_append, run_cons, run_nil, local_tick, run_fetch]
    unfold pair saved first at *
    simp only [pin, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p; rw [result]; exact pin p
  · intro i hi
    rw [result]
    simp only [evalCodeStep, List.length_append, List.length_singleton] at hi ⊢
    by_cases early : i < xs.length
    · rw [List.getElem_append_left early]
      rw [ite_eq_right (by omega)]
      simp only [pair, (right _).1, same.data i early]
    · obtain rfl : i = xs.length := by omega
      rw [List.getElem_append_right le_rfl]
      simpa only [add_neg_cancel, ite_true, Nat.sub_self, List.getElem_cons_zero] using out
  · intro p
    rw [result]
    simp only [pair, (right p).1, saved, local_tick, first, (left p).1]

private def gates (n : ℕ) (gs : List Gate) :=
  gs.zipIdx.flatMap fun pair => gate (n + pair.2) pair.1

private theorem gates_spec {xs : List Bool} {s : Row} (ok : Wires s xs) (gs : List Gate) :
    let values := evalCode Boolean.interpretation false xs gs
    values.length = xs.length + gs.length ∧ Wires (run (gates xs.length gs) s) values ∧
      ∀ p, (run (gates xs.length gs) s p).answer = (s p).answer := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨rfl, ok, fun _ => rfl⟩
  | append_singleton gs g ih =>
    obtain ⟨len, wires, kept⟩ := ih
    have more : gates xs.length (gs ++ [g]) =
        gates xs.length gs ++ gate (xs.length + gs.length) g := by
      simp [gates, List.zipIdx_append, List.flatMap_append]
    have step := gate_spec wires g
    rw [len] at step
    dsimp only
    rw [more, run_append, evalCode_append_singleton]
    exact ⟨by simp [len, Nat.add_assoc], step.1, fun p => (step.2 p).trans (kept p)⟩

private def push (n i : ℕ) :=
  readWire n i true ++ [fun l c _ =>
    { c with answer := if c.origin then c.scratch else l.answer }]

private def outputs (n : ℕ) (os : List ℕ) := os.reverse.flatMap (push n)

private theorem outputs_spec {s : Row} {xs tail : List Bool} (ok : Wires s xs)
    (kept : Prenex.Stores s 0 tail) (os : List ℕ) :
    Wires (run (outputs xs.length os) s) xs ∧
    Frame (run (outputs xs.length os) s) (os.map (xs.getD · false) ++ tail) := by
  induction os with
  | nil => exact ⟨ok, ok.pin, kept⟩
  | cons i os ih =>
    obtain ⟨wires, pin, store⟩ := ih
    have next := read_spec wires i true
    have more : outputs xs.length (i :: os) = outputs xs.length os ++ push xs.length i := by
      simp [outputs, List.flatMap_append]
    rw [more, run_append, push, run_append, run_cons, run_nil]
    have same : Wires (tick (fun l c _ =>
        { c with answer := if c.origin then c.scratch else l.answer })
        (run (readWire xs.length i true) (run (outputs xs.length os) s))) xs := by
      constructor
      · intro p; simp only [tick, (next p).1, pin]
      · intro j hj; simp only [tick, (next j).1, wires.data j hj]
    refine ⟨same, same.pin, ?_⟩
    intro j hj
    simp only [List.map_cons, List.cons_append] at hj ⊢
    cases j with
    | zero =>
      have origin := congrArg Cell.origin (next 0).1
      simp only [tick, Nat.cast_zero, zero_add, origin, pin, decide_true, ite_true,
        List.getElem_cons_zero]
      exact (next 0).2
    | succ j =>
      simpa [tick, (next _).1, pin, show (j : ℤ)+1 ≠ 0 by omega] using
        store j (by simpa using hj)

def update (n : ℕ) (code : CircuitCode) : Code :=
  localOp (fun c => { c with data := c.answer }) ::
    (fetch Cell.answer n ++ [localOp fun c => { c with answer := c.scratch }] ++
      gates n code.1 ++ outputs (n + code.1.length) code.2)

theorem update_spec {s : Row} (code : CircuitCode) (xs tail : List Bool)
    (ok : Frame s (xs ++ tail)) :
    Frame (run (update xs.length code) s) (evalCircuitOutputs code xs ++ tail) := by
  let copied := tick (localOp fun c => { c with data := c.answer }) s
  let prepared := tick (localOp fun c => { c with answer := c.scratch })
    (run (fetch Cell.answer xs.length) copied)
  have wires : Wires prepared xs := by
    constructor
    · intro p; simp only [prepared, copied, local_tick, run_fetch, ok.pin]
    · intro i hi
      simp only [prepared, copied, local_tick, run_fetch]
      rw [← zero_add (i : ℤ), ok.store _ (by simp; omega), List.getElem_append_left hi]
  have saved : Prenex.Stores prepared 0 tail := by
    intro i hi
    simp only [prepared, copied, local_tick, run_fetch, zero_add, ← Nat.cast_add]
    rw [Nat.add_comm, ← zero_add (↑(xs.length+i) : ℤ), ok.store _ (by simp [hi]),
      List.getElem_append_right (by omega)]
    simp
  obtain ⟨len, values, same⟩ := gates_spec wires code.1
  have out := (outputs_spec values (tail := tail) (fun i hi => (same _).trans (saved i hi))
    code.2).2
  rw [len] at out
  rw [update, run_cons, run_append, run_append, run_append, run_cons, run_nil,
    evalCircuitOutputs, evalOutputs]
  exact out

/-- Move the short common fields in front of an arbitrarily long trace
with a single long shift, followed by short register operations. -/
def front (distance width : ℕ) : Code :=
  fetch Cell.answer distance ++ [localOp fun c => { c with data := c.scratch }] ++
    outputs width (List.range width)

theorem front_spec {s : Row} (trace xs tail : List Bool) (ok : Frame s (trace ++ xs ++ tail)) :
    Frame (run (front trace.length xs.length) s) (xs ++ trace) := by
  let copied := tick (localOp fun c => { c with data := c.scratch })
    (run (fetch Cell.answer trace.length) s)
  have wires : Wires copied xs := by
    refine ⟨fun p => by simp only [copied, local_tick, run_fetch, ok.pin], ?_⟩
    intro i hi
    simp only [copied, local_tick, run_fetch, ← Nat.cast_add]
    rw [Nat.add_comm, ← zero_add (↑(trace.length+i) : ℤ), ok.store _ (by simp; omega),
      List.getElem_append_left (by simp [hi]), List.getElem_append_right (by omega)]
    simp
  have saved : Prenex.Stores copied 0 trace := by
    intro i hi
    simp only [copied, local_tick, run_fetch]
    rw [ok.store _ (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left hi]
  have out := (outputs_spec wires saved (List.range xs.length)).2
  have recover : (List.range xs.length).map (xs.getD · false) = xs := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [List.getElem?_eq_getElem hi]
  rw [recover] at out
  rw [front, run_append, run_append, run_cons, run_nil]
  exact out

section Generation
open ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {n i : α → ℕ}

private theorem fetch_poly (track : Cell → Bool) (forward : Bool)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => fetch track (if forward then ↑(n a) else -↑(n a)))
      enc (wordEnc Op) := by
  have copy : ComputableInPolyTime (fun _ : α => [localOp fun c => { c with scratch := track c }])
      enc (wordEnc Op) := .const _
  refine (copy.listAppend' (hn.replicate (.const (pull forward)))).of_enc_eq ?_
  intro a
  cases forward <;> cases n a <;> rfl

-- Wire numbers are binary. Saturate before writing any unary shift,
-- including for malformed codes with excessively large addresses.
private theorem read_poly (output : Bool)
    (hn : ComputableInPolyTime n enc encUnary) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => readWire (n a) (i a) output) enc (wordEnc Op) := by
  have index := hn.binary_min_unary' hi
  have distance : ComputableInPolyTime
      (fun a => if output then min (n a) (i a) else n a - min (n a) (i a)) enc encUnary := by
    cases output
    · exact hn.unary_sub' index
    · exact index
  refine ((index.unary_lt' hn).ite' (fetch_poly Cell.data output distance)
    (.const [localOp fun c => { c with scratch := false }])).of_enc_eq ?_
  intro a
  by_cases fit : i a < n a
  · cases output <;> simp [readWire, min_eq_right fit.le, fit]
  · simp [readWire, min_eq_left (le_of_not_gt fit), fit]

theorem front_short_poly : ComputableInPolyTime
    (fun width => [localOp fun c => { c with data := c.scratch }] ++
      outputs width (List.range width)) encUnary (wordEnc Op) := by
  have one := (read_poly true (ComputableInPolyTime.fst encUnary encNat) (.snd _ _)).listAppend'
    (.const [fun l c _ => { c with answer := if c.origin then c.scratch else l.answer }])
  have indices : ComputableInPolyTime List.range encUnary (encList encNat) := by
    simpa using unary_to_binary.map.comp range
  exact (ComputableInPolyTime.const [localOp fun c => { c with data := c.scratch }]).listAppend'
    (flatMapWith one .id' ((listReverse encNat).comp indices))

private theorem gate_poly : ComputableInPolyTime (fun q : ℕ × Gate => gate q.1 q.2)
    (encProd encUnary Boolean.encGate) (wordEnc Op) := by
  have count := ComputableInPolyTime.fst encUnary Boolean.encGate
  have parts := ComputableInPolyTime.snd encUnary Boolean.encGate
  have readArg (j : ℕ) := read_poly false count
    (listGetD_dyn parts.snd' (.const j) (unary_to_binary.comp count))
  have compute : ComputableInPolyTime (fun op : Boolean.Op =>
      [localOp fun c => { c with fresh := applyOp op c.term c.scratch }])
      Boolean.encOp (wordEnc Op) := .of_finite _
  have first := (readArg 0).listAppend' (.const [localOp fun c => { c with term := c.scratch }])
  have pair := (first.listAppend' (readArg 1)).listAppend' (compute.comp parts.fst')
  exact (pair.listAppend' (fetch_poly Cell.origin false count)).listAppend'
    (.const [localOp fun c => { c with data := if c.scratch then c.fresh else c.data }])

theorem update_poly {code : α → CircuitCode}
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime code enc Boolean.encCode) :
    ComputableInPolyTime (fun a => update (n a) (code a)) enc (wordEnc Op) := by
  have gs := hc.fst'
  have values := hn.unary_add' ((length_list Boolean.encGate).comp gs)
  have program : ComputableInPolyTime (fun a => gates (n a) (code a).1) enc (wordEnc Op) := by
    have arg := ComputableInPolyTime.snd encUnary (encProd Boolean.encGate encUnary)
    have base := ComputableInPolyTime.fst encUnary (encProd Boolean.encGate encUnary)
    have one := gate_poly.comp ((base.unary_add' arg.snd').prod arg.fst')
    exact flatMapWith one hn ((zipIdx Boolean.encGate).comp gs)
  have result : ComputableInPolyTime (fun a => outputs (n a + (code a).1.length) (code a).2)
      enc (wordEnc Op) := by
    have one := (read_poly true (ComputableInPolyTime.fst encUnary encNat) (.snd _ _)).listAppend'
      (.const [fun l c _ => { c with answer := if c.origin then c.scratch else l.answer }])
    exact flatMapWith one values ((listReverse encNat).comp hc.snd')
  exact (ComputableInPolyTime.const (localOp fun c => { c with data := c.answer })).cons'
    ((((fetch_poly Cell.answer true hn).listAppend'
      (.const [localOp fun c => { c with answer := c.scratch }])).listAppend' program).listAppend'
        result)

/-- Uniform array realization of any short polynomial-time routine.
The parameter `a` is available to the compiler; `xs` is only available
at run time. No assumption is made about the length of `tail`. -/
theorem realize {m : α → ℕ} {f : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hf : ComputableInPolyTime f (encProd enc encBits) encBits)
    (size : ∀ a xs, xs.length = n a → (f (a,xs)).length = m a) :
    ∃ program : α → Code, ComputableInPolyTime program enc (wordEnc Op) ∧
      ∀ a xs tail s, xs.length = n a → Frame s (xs ++ tail) →
        Frame (run (program a) s) (f (a,xs) ++ tail) := by
  obtain ⟨c, _, gen, _, correct⟩ := CircuitValue.exists_uniformCircuitFamily_exact hn hm hf size
  refine ⟨_, update_poly hn gen, ?_⟩
  intro a xs tail s width input
  have result := update_spec (c a).code xs tail input
  rw [width, correct a xs width] at result
  exact result

end Generation

/-- A register routine with a contract restricted to its intended
input and output widths. The generated circuit is total on bit strings. -/
structure Routine {α : Type} (enc : α ↪ List Bool) (input output : α → ℕ)
    (f : α → List Bool → List Bool) where
  code : α → Code
  gen : ComputableInPolyTime code enc (wordEnc Op)
  spec : ∀ a xs tail s, xs.length = input a → (f a xs).length = output a →
    Frame s (xs ++ tail) → Frame (run (code a) s) (f a xs ++ tail)

theorem build {α : Type} {enc : α ↪ List Bool} {input output : α → ℕ}
    {f : α → List Bool → List Bool}
    (hi : ComputableInPolyTime input enc encUnary)
    (ho : ComputableInPolyTime output enc encUnary)
    (hf : ComputableInPolyTime (fun q : α × List Bool => f q.1 q.2) (encProd enc encBits) encBits) :
    Nonempty (Routine enc input output f) := by
  let padded := fun q : α × List Bool =>
    (f q.1 q.2 ++ List.replicate (output q.1) false).take (output q.1)
  have width := ho.comp (ComputableInPolyTime.fst enc encBits)
  have poly : ComputableInPolyTime padded (encProd enc encBits) encBits :=
    (hf.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp width)).bitsTakeWithInput width
  obtain ⟨code, gen, spec⟩ := realize hi ho poly (by intros; simp [padded])
  refine ⟨code, gen, ?_⟩
  intro a xs tail s len out frame
  have result := spec a xs tail s len frame
  have eq : padded (a,xs) = f a xs := by
    simp only [padded, ← out, List.take_left]
  rwa [eq] at result

def openInput : Op := fun _ c r => { c with answer := r.arg }

theorem open_spec (xs : List Bool) : Frame (tick openInput (start xs)) xs := by
  refine ⟨fun _ => rfl, ?_⟩
  intro i hi
  simp [tick, openInput, start, List.getElem?_eq_getElem hi]

-- Mark exactly positions 1 through m. Unread answers and arbitrary
-- scratch bits must not leak into the next packed evaluator.
private def extend : Op := fun l c _ => { c with anchor := l.origin || l.anchor }

private def mask (m : ℕ) : Code :=
  localOp (fun c => { c with anchor := false }) :: List.replicate m extend

private theorem mask_spec {s : Row} {xs : List Bool} (ok : Frame s xs) (m : ℕ) (p : ℤ) :
    run (mask m) s p = { s p with anchor := decide (0 < p ∧ p ≤ m) } := by
  induction m generalizing p with
  | zero => simp [mask, show ¬(0 < p ∧ p ≤ 0) by omega]
  | succ m ih =>
    rw [show mask (m+1) = mask m ++ [extend] by simp [mask, List.replicate_succ'],
      run_append, run_cons, run_nil]
    have step : (decide (p-1 = 0) || decide (0 < p-1 ∧ p-1 ≤ m)) =
        decide (0 < p ∧ p ≤ ↑(m+1)) := by
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    simp only [tick, extend, ih, ok.pin, step]

def closeInput (m : ℕ) : Code :=
  mask m ++ [fun l c _ => { origin := c.origin, arg := c.anchor && l.answer }]

theorem close_spec {s : Row} {xs tail : List Bool} (ok : Frame s (xs ++ tail)) :
    run (closeInput xs.length) s = start xs := by
  funext p
  rw [closeInput, run_append, run_cons, run_nil]
  simp only [tick, mask_spec ok, start, ok.pin]
  by_cases inside : 0 < p ∧ p ≤ xs.length
  · have hi : p.toNat-1 < xs.length := by omega
    have addr : p-1 = 0 + (↑(p.toNat-1) : ℤ) := by omega
    rw [addr, ok.store _ (by simp; omega), List.getElem_append_left hi]
    simp [inside, List.getElem?_eq_getElem hi]
  · by_cases pos : 0 < p
    · simp [pos, show ¬p ≤ xs.length by omega,
        List.getElem?_eq_none (show xs.length ≤ p.toNat-1 by omega)]
    · simp [pos]

theorem close_poly {α : Type} {enc : α ↪ List Bool} {m : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => closeInput (m a)) enc (wordEnc Op) := by
  have mark := hm.replicate (ComputableInPolyTime.const (encOut := encFinite Op) extend)
  exact ((ComputableInPolyTime.const
    (localOp fun c => { c with anchor := false })).cons' mark).listAppend'
      (.const ([fun l c _ => { origin := c.origin, arg := c.anchor && l.answer }] : Code))

theorem route {α : Type} {enc : α ↪ List Bool} {n m : α → ℕ} {f : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hf : ComputableInPolyTime f (encProd enc encBits) encBits)
    (size : ∀ a xs, xs.length = n a → (f (a,xs)).length = m a) :
    ∃ program : α → Code, ComputableInPolyTime program enc (wordEnc Op) ∧
      ∀ a xs, xs.length = n a → run (program a) (start xs) = start (f (a,xs)) := by
  obtain ⟨code, gen, spec⟩ := realize hn hm hf size
  refine ⟨_, (ComputableInPolyTime.const openInput).cons' (gen.listAppend' (close_poly hm)), ?_⟩
  intro a xs width
  have result := spec a xs [] _ width (by rw [List.append_nil]; exact open_spec xs)
  rw [run_cons, run_append, ← size a xs width]
  exact close_spec result

end CellularAutomata.Separation.Orbit.Registers
