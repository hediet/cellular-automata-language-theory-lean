import CellularAutomata.proofs.conditional.packed
import CellularAutomata.proofs.conditional.search

/-!
# Streaming a template into packed CA blocks

A slot is fixed, exterior, or consumes the next bit of the compact
assignment. Its fixed-size macro pushes one block to the left of the
origin. For a T-letter input we push T exterior blocks, then T input
blocks, then translate right by T blocks. This initializes the entire
cone needed through generation T-1, including the nonquiescent exterior.
-/

namespace CellularAutomata.Separation.Packed

inductive Slot where
  | fixed (letter : Option Token)
  | hole
  deriving Fintype

namespace Slot

def read : Slot → Bool → Option Token
  | fixed letter, _ => letter
  | hole, v => some (Query.given v)

def rest : Slot → Word Bool → Word Bool
  | fixed _, h => h
  | hole, h => h.tail

def fill : List Slot → Word Bool → List (Option Token)
  | [], _ => []
  | a :: as, h => a.read (h[0]?.getD false) :: fill as (a.rest h)

@[simp] theorem fill_length (slots : List Slot) (h : Word Bool) :
    (fill slots h).length = slots.length := by
  induction slots generalizing h <;> simp [fill, *]

theorem fill_fixed (xs : List (Option Token)) (slots : List Slot) (h : Word Bool) :
    fill (xs.map fixed ++ slots) h = xs ++ fill slots h := by
  induction xs <;> simp [fill, read, rest, *]

end Slot

noncomputable section

private structure Supplied (s : Row) (h : Word Bool) : Prop where
  pin : ∀ p, (s p).origin = decide (p = 0)
  input : ∀ i : ℕ, (s (i+1)).arg = h[i]?.getD false

private theorem supplied (h : Word Bool) : Supplied (start h) h := by
  refine ⟨fun _ => rfl, ?_⟩
  intro i
  simp [start]

private def prepare : Slot → Op
  | .fixed _ => idle
  | .hole => fun _ c r => { c with arg := r.arg }

private theorem prepare_input {s : Row} {h : Word Bool} (ok : Supplied s h) (a : Slot) :
    Supplied (tick (prepare a) s) (a.rest h) ∧
      a.read (tick (prepare a) s 0).arg = a.read (h[0]?.getD false) := by
  cases a with
  | fixed _ => exact ⟨ok, rfl⟩
  | hole =>
    refine ⟨⟨ok.pin, ?_⟩, congrArg (Slot.read .hole) (ok.input 0)⟩
    intro i
    change (s (i+1+1)).arg = h.tail[i]?.getD false
    rw [List.getElem?_tail, ← ok.input (i+1), Nat.cast_add, Nat.cast_one]

private abbrev Bit := Bool → Bool × Bool

private def pair (c : Cell) := (c.anchor,c.data)

private def push (bit : Bit) : Op := fun _ c r =>
  let next := if r.origin then bit r.arg else pair r
  { c with anchor := next.1, data := next.2 }

private theorem push_frame (bits : List Bit) (s : Row) (p : ℤ) :
    let c := run (bits.map push) s p
    c.origin = (s p).origin ∧ c.arg = (s p).arg ∧ c.answer = (s p).answer := by
  induction bits generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons bit bits ih => exact ih (tick (push bit) s)

private theorem push_supplied (bits : List Bit) {s : Row} {h : Word Bool} (ok : Supplied s h) :
    Supplied (run (bits.map push) s) h :=
  ⟨fun p => (push_frame bits s p).1.trans (ok.pin p),
   fun i => (push_frame bits s _).2.1.trans (ok.input i)⟩

private theorem push_old (bits : List Bit) {s : Row} {h : Word Bool} (ok : Supplied s h)
    (x : ℤ) (neg : x < 0) :
    pair (run (bits.map push) s (x-bits.length)) = pair (s x) := by
  induction bits generalizing x s with
  | nil => simp
  | cons bit bits ih =>
    have ready : Supplied (tick (push bit) s) h := push_supplied [bit] ok
    rw [List.map_cons, run_cons, List.length_cons,
      show x-↑(bits.length+1) = x-1-bits.length by omega,
      ih ready (x-1) (by omega)]
    simp [pair, tick, push, ok.pin, neg.ne]

private theorem push_new (bits : List Bit) {s : Row} {h : Word Bool} (ok : Supplied s h)
    (i : ℕ) (hi : i < bits.length) :
    pair (run (bits.map push) s ((i : ℤ)-bits.length)) = bits[i] (s 0).arg := by
  induction bits generalizing s i with
  | nil => simp at hi
  | cons bit bits ih =>
    have ready : Supplied (tick (push bit) s) h := push_supplied [bit] ok
    rw [List.map_cons, run_cons, List.length_cons]
    cases i with
    | zero =>
      rw [show (↑(0 : ℕ) : ℤ)-↑(bits.length+1) = -1-bits.length by omega,
        push_old bits ready (-1) (by omega)]
      simp [pair, tick, push, ok.pin]
    | succ i =>
      rw [show (↑(i+1) : ℤ)-↑(bits.length+1) = i-(bits.length : ℤ) by omega,
        ih ready i (by simpa using hi)]
      rfl

variable (C : CA_rt Token)

private def pattern (a : Slot) : List Bit := List.ofFn fun i : Fin (width C) => fun bit =>
  (decide (i.val = 0), decide (i.val = number C (C.embed (a.read bit))))

private def emit (a : Slot) : Code := prepare a :: (pattern C a).map push

private theorem old_block (a : Slot) {s : Row} {h : Word Bool} (ok : Supplied s h)
    {p : ℤ} (neg : p < 0) {q : C.Q} (block : Block C s p q) :
    Block C (run (emit C a) s) (p-1) q := by
  intro i hi
  have shift := push_old (pattern C a) (prepare_input ok a).1 (p*width C+i) (by
    have bound := Int.mul_le_mul_of_nonneg_right (show p ≤ -1 by omega)
      (show (0 : ℤ) ≤ width C by omega)
    rw [neg_one_mul] at bound
    omega)
  rw [show (pattern C a).length = width C by simp [pattern]] at shift
  have same : pair (tick (prepare a) s (p*width C+i)) = pair (s (p*width C+i)) := by
    cases a <;> rfl
  rw [emit, run_cons, Int.sub_mul, one_mul,
    show p*width C - (width C : ℤ)+i = p*width C+i-width C by omega]
  exact ⟨(congrArg Prod.fst (shift.trans same)).trans (block i hi).1,
    (congrArg Prod.snd (shift.trans same)).trans (block i hi).2⟩

private theorem new_block (a : Slot) {s : Row} {h : Word Bool} (ok : Supplied s h) :
    Block C (run (emit C a) s) (-1) (C.embed (a.read (h[0]?.getD false))) := by
  intro i hi
  have insert := push_new (pattern C a) (prepare_input ok a).1 i (by simpa [pattern] using hi)
  simp only [pattern, List.length_ofFn, List.getElem_ofFn, (prepare_input ok a).2] at insert
  rw [emit, run_cons, neg_one_mul, show -(width C : ℤ)+i = i-(width C : ℤ) by omega]
  exact ⟨congrArg Prod.fst insert, congrArg Prod.snd insert⟩

private theorem stream (slots : List Slot) {s : Row} {h : Word Bool} (ok : Supplied s h) :
    let r := run (slots.flatMap (emit C)) s
    (∀ p, (r p).answer = (s p).answer) ∧
    (∀ p : ℤ, p < 0 → ∀ q, Block C s p q → Block C r (p-slots.length) q) ∧
    ∀ (i : ℕ) (a : Option Token), (Slot.fill slots h)[i]? = some a →
      Block C r ((i : ℤ)-slots.length) (C.embed a) := by
  induction slots generalizing s h with
  | nil => simp [Slot.fill]
  | cons a slots ih =>
    have ready : Supplied (run (emit C a) s) (a.rest h) :=
      push_supplied (pattern C a) (prepare_input ok a).1
    obtain ⟨preserved, older, loaded⟩ := ih ready
    rw [List.flatMap_cons, run_append, List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro p
      rw [preserved, emit, run_cons, (push_frame _ _ _).2.2]
      cases a <;> rfl
    · intro p neg q block
      rw [show p-↑(slots.length+1) = p-1-slots.length by omega]
      exact older (p-1) (by omega) q (old_block C a ok neg block)
    · intro i symbol lookup
      cases i with
      | zero =>
        rw [Slot.fill, List.getElem?_cons_zero, Option.some.injEq] at lookup
        rw [← lookup, show (↑(0 : ℕ) : ℤ)-↑(slots.length+1) = -1-slots.length by omega]
        exact older (-1) (by omega) _ (new_block C a ok)
      | succ i =>
        rw [show (↑(i+1) : ℤ)-↑(slots.length+1) = i-(slots.length : ℤ) by omega]
        exact loaded i symbol lookup

private def move : Op := fun l c _ => { c with anchor := l.anchor, data := l.data }

private theorem translate (n : ℕ) (s : Row) (p : ℤ) :
    let c := run (List.replicate n move) s p
    c.answer = (s p).answer ∧ pair c = pair (s (p-n)) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', run_append, run_cons, run_nil]
    exact ⟨(ih p).1, (ih (p-1)).2.trans (by rw [show p-1-n = p-↑(n+1) by omega])⟩

private def padded (slots : List Slot) := List.replicate slots.length (Slot.fixed none) ++ slots

def load (slots : List Slot) : Code :=
  (padded slots).flatMap (emit C) ++ List.replicate (slots.length * width C) move

private def pairs := [(false,false), (false,true), (true,false), (true,true)]

private def writes : Code :=
  pairs.flatMap fun lo => pairs.map fun hi => push (fun bit => if bit then hi else lo)

/-- The complete instruction palette of the simulator: idle, consume, move,
sixteen possible two-bit writes, and eleven update/readout entries. -/
def instructions : Code := idle :: prepare .hole :: move :: (writes ++ updates)

theorem updates_subset : updates ⊆ instructions :=
  List.subset_cons_of_subset _ (List.subset_cons_of_subset _
    (List.subset_cons_of_subset _ (List.subset_append_right _ _)))

private theorem write_mem (f : Bit) : push f ∈ writes := by
  have contains (a : Bool × Bool) : a ∈ pairs := by
    rcases a with ⟨_|_, _|_⟩ <;> simp [pairs]
  refine List.mem_flatMap.mpr ⟨f false, contains _, List.mem_map.mpr ⟨f true, contains _, ?_⟩⟩
  apply congrArg push
  funext bit
  cases bit <;> rfl

theorem load_subset (slots : List Slot) : load C slots ⊆ instructions := by
  apply List.append_subset.mpr
  constructor
  · intro op used
    obtain ⟨slot, _, h⟩ := List.mem_flatMap.mp used
    rcases List.mem_cons.mp h with rfl | written
    · cases slot
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp written
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (write_mem f))))
  · exact List.replicate_subset.mpr (Or.inr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem load_origin (slots : List Slot) (initial : Row) (p : ℤ) :
    (run (load C slots) initial p).origin = (initial p).origin := by
  have stream_pin (xs : List Slot) (s : Row) :
      (run (xs.flatMap (emit C)) s p).origin = (s p).origin := by
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons, run_append, ih, emit, run_cons, (push_frame _ _ _).1]
      cases a <;> rfl
  have move_pin (n : ℕ) (s : Row) :
      (run (List.replicate n move) s p).origin = (s p).origin := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => exact ih (tick move s)
  rw [load, run_append, move_pin, stream_pin]

theorem load_pin (slots : List Slot) (input : Word Bool) (p : ℤ) :
    (run (load C slots) (start input) p).origin = decide (p = 0) :=
  load_origin C slots (start input) p

private theorem aligned_input (w : Word Token) (p : ℤ) (lo : -(w.length : ℤ) ≤ p)
    (hi : p < w.length) :
    (List.replicate w.length none ++ w.map some)[(p+w.length).toNat]? =
      some (word_to_config w p) := by
  rw [List.getElem?_append, List.length_replicate]
  by_cases neg : p < 0
  · rw [if_pos (by omega), List.getElem?_replicate_of_lt (by omega),
      word_to_config_apply, dif_neg (by omega)]
  · rw [if_neg (by omega), show (p+w.length).toNat-w.length = p.toNat by omega,
      List.getElem?_map, List.getElem?_eq_getElem (by omega),
      word_to_config_apply, dif_pos (by omega)]
    rfl

/-- The answer track can carry independent data through the entire loader. -/
theorem load_from (s : Row) (slots : List Slot) (input : Word Bool) (w : Word Token)
    (pin : ∀ p, (s p).origin = decide (p = 0))
    (args : ∀ i : ℕ, (s (i+1)).arg = input[i]?.getD false)
    (render : Slot.fill slots input = w.map some) :
    let r := run (load C slots) s
    (∀ p, (r p).answer = (s p).answer) ∧ ∀ p : ℤ, -(w.length : ℤ) ≤ p → p < w.length →
      Block C r p (C.embed (word_to_config w p)) := by
  have len : slots.length = w.length := by simpa using congrArg List.length render
  have filled : Slot.fill (padded slots) input =
      List.replicate w.length none ++ w.map some := by
    rw [padded, len, ← List.map_replicate (f := Slot.fixed) (a := none), Slot.fill_fixed, render]
  obtain ⟨preserved, _, loaded⟩ := stream C (padded slots) (s := s) (h := input) ⟨pin, args⟩
  rw [load, run_append, len]
  refine ⟨fun p => (translate _ _ p).1.trans (preserved p), ?_⟩
  intro p lo hi i bound
  have init := loaded (p+w.length).toNat _ (filled ▸ aligned_input w p lo hi)
  rw [show (↑(p+w.length).toNat : ℤ)-(padded slots).length = p-w.length by
    simp only [padded, List.length_append, List.length_replicate, len]; omega] at init
  have shifted := (translate (slots.length * width C)
    (run ((padded slots).flatMap (emit C)) s) (p*width C+i)).2
  rw [Nat.cast_mul, len, show p*width C+i-(w.length : ℤ)*width C =
    (p-w.length)*width C+i by rw [Int.sub_mul]; omega] at shifted
  exact ⟨(congrArg Prod.fst shifted).trans (init i bound).1,
    (congrArg Prod.snd shifted).trans (init i bound).2⟩

theorem load_spec (slots : List Slot) (input : Word Bool) (w : Word Token)
    (render : Slot.fill slots input = w.map some) :
    let r := run (load C slots) (start input)
    (r 0).answer = false ∧ ∀ p : ℤ, -(w.length : ℤ) ≤ p → p < w.length →
      Block C r p (C.embed (word_to_config w p)) := by
  obtain ⟨kept, blocks⟩ := load_from C (start input) slots input w
    (supplied input).pin (supplied input).input render
  exact ⟨kept 0, blocks⟩

theorem load_length (slots : List Slot) :
    (load C slots).length = (slots.length+slots.length)*(width C+1) + slots.length*width C := by
  simp only [load, List.length_append, List.length_replicate, List.length_flatMap, emit, pattern,
    List.length_cons, List.length_map, List.length_ofFn, List.map_const', List.sum_replicate,
    smul_eq_mul, padded, List.length_append, List.length_replicate]

/-- Loading substitutes fixed words for slots and translates by one fixed
macro per slot. The same layout works for every input length. -/
theorem load_layout : ∃ (write : Slot → Code) (shift : Code), ∀ slots : List Slot,
    load C slots = (List.replicate slots.length (Slot.fixed none) ++ slots).flatMap write ++
      repeatCode slots.length shift := by
  refine ⟨emit C, List.replicate (width C) move, ?_⟩
  have eq (n : ℕ) : repeatCode n (List.replicate (width C) move) =
      List.replicate (n*width C) move := by
    induction n with
    | zero => simp
    | succ n ih => rw [repeat_succ_right, ih, Nat.succ_mul, List.replicate_add]
  intro slots
  rw [eq]
  rfl

theorem load_pass : Pass (load C) := by
  obtain ⟨write, shift, layout⟩ := load_layout C
  have pad : Pass padded :=
    (Pass.size.replicate (Slot.fixed none)).append Pass.identity
  rw [funext layout]
  exact (pad.flatMap write).append (pass_repeat Pass.size shift)

end
end CellularAutomata.Separation.Packed
