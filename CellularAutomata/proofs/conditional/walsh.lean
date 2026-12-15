import CellularAutomata.proofs.conditional.strip

/-!
# A fixed strip for every sliding truth table

Over the integers modulo three, a pair of values `x,y` can be written as
`-(x+y) + (-1)^bit * (y-x)`. Recurse on the oldest bit first. The sign
is reversible, so a single register replaces the stack, and the expensive
long shifts occur least often. A command moves one column per tick.
-/

namespace CellularAutomata.Separation.Strip.Walsh

variable {r : ℕ}

private inductive Cmd where
  | wait
  | copy
  | shift
  | toggle
  | add (coefficient : Fin 3)
  deriving DecidableEq, Inhabited, Fintype

private structure Reg where
  bit : Bool
  cursor : Bool := false
  negative : Bool := false
  total : Fin 3 := 0
  deriving DecidableEq, Inhabited, Fintype

private def signed (neg : Bool) (x : Fin 3) := if neg then -x else x

private def act (command : Cmd) (left : Bool) (self : Reg) : Reg :=
  match command with
  | .wait => self
  | .copy => { self with cursor := self.bit }
  | .shift => { self with cursor := left }
  | .toggle => { self with negative := self.negative ^^ left }
  | .add x => { self with total := self.total + signed self.negative x }

private def tick (state : Fin r → Reg) (command : Cmd) (j : Fin r) : Reg :=
  act command (if h : 0 < j.val then (state ⟨j.val-1, by omega⟩).cursor else false) (state j)

private def play (code : List Cmd) (state : Fin r → Reg) := code.foldl tick state

@[simp] private theorem play_append (a b : List Cmd) (state : Fin r → Reg) :
    play (a ++ b) state = play b (play a state) := List.foldl_append

private theorem bit (code : List Cmd) (state : Fin r → Reg) (j : Fin r) :
    (play code state j).bit = (state j).bit := by
  induction code generalizing state with
  | nil => rfl
  | cons op code ih =>
    show (play code (tick state op) j).bit = _
    rw [ih]
    cases op <;> rfl

private def fetch (n : ℕ) := Cmd.copy :: List.replicate n Cmd.shift
private def flip (n : ℕ) := fetch n ++ [.toggle]

private theorem fetch_spec (n : ℕ) (s : Fin r → Reg) (j : Fin r) (room : n ≤ j.val) :
    play (fetch n) s j = { s j with cursor := (s ⟨j.val-n, by omega⟩).bit } := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    let prev : Fin r := ⟨j.val-1, by omega⟩
    have len : n ≤ prev.val := by simp only [prev]; omega
    have index : (⟨prev.val-n, by omega⟩ : Fin r) = ⟨j.val-(n+1), by omega⟩ := by
      apply Fin.ext
      show j.val-1-n = j.val-(n+1)
      omega
    rw [show fetch (n+1) = fetch n ++ [.shift] by simp [fetch, List.replicate_succ'],
      play_append]
    show tick (play (fetch n) s) .shift j = _
    rw [tick, dite_eq_left (by omega), ih j (by omega), ih prev len, index]
    rfl

private theorem flip_spec (n : ℕ) (s : Fin r → Reg) (j : Fin r) (room : n+1 ≤ j.val) :
    let result := play (flip n) s j
    result.negative = ((s j).negative ^^ (s ⟨j.val-1-n, by omega⟩).bit) ∧
      result.total = (s j).total := by
  rw [flip, play_append]
  change (tick (play (fetch n) s) .toggle j).negative = _ ∧
    (tick (play (fetch n) s) .toggle j).total = _
  rw [tick, dite_eq_left (by omega), fetch_spec n s j (by omega),
    fetch_spec n s ⟨j.val-1, by omega⟩ (by simp; omega)]
  exact ⟨rfl, rfl⟩

private abbrev Values := Word Bool → Fin 3

private def even (f : Values) (x : Word Bool) := -(f (x ++ [false]) + f (x ++ [true]))
private def odd (f : Values) (x : Word Bool) := f (x ++ [true]) - f (x ++ [false])

private def synth : ℕ → Values → List Cmd
  | 0, f => [.add (f [])]
  | n+1, f => synth n (even f) ++ flip n ++ synth n (odd f) ++ flip n

private theorem size (n : ℕ) (f : Values) :
    (synth n f).length + 2*n + 6 = 7*2^n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have lo := ih (even f)
    have hi := ih (odd f)
    simp only [synth, flip, fetch, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, pow_succ]
    omega

private theorem combine (f : Values) (x : Word Bool) (z sign : Bool) (acc : Fin 3) :
    acc + signed sign (even f x) + signed (sign ^^ z) (odd f x) =
      acc + signed sign (f (x ++ [z])) := by
  have identity : ∀ (a u v : Fin 3) (s t : Bool),
      a + signed s (-(u+v)) + signed (s ^^ t) (v-u) =
        a + signed s (if t then v else u) := by decide
  rw [even, odd, identity]
  cases z <;> rfl

private def view (s : Fin r → Reg) (j : Fin r) (n : ℕ) :=
  Query.window n (List.ofFn (fun i => (s i).bit)) j.val

private theorem view_play (code : List Cmd) (s : Fin r → Reg) (j : Fin r) (n : ℕ) :
    view (play code s) j n = view s j n := by simp only [view, bit]

private theorem view_succ (s : Fin r → Reg) (j : Fin r) (n : ℕ) (room : n+1 ≤ j.val) :
    view s j (n+1) = view s j n ++ [(s ⟨j.val-1-n, by omega⟩).bit] := by
  have len : ((List.ofFn (fun i => (s i).bit)).take j.val).length = j.val := by
    simp [j.isLt.le]
  simp only [view, Query.window, List.take_succ_eq_append_getElem
    (show n < ((List.ofFn (fun i => (s i).bit)).take j.val).reverse.length by
      rw [List.length_reverse, len]; omega), List.getElem_reverse, List.getElem_take,
    List.getElem_ofFn, len]

private theorem synthesis (n : ℕ) (f : Values) (s : Fin r → Reg) (j : Fin r) (room : n ≤ j.val) :
    let out := play (synth n f) s j
    out.negative = (s j).negative ∧
    out.total = (s j).total + signed (s j).negative (f (view s j n)) := by
  induction n generalizing f s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    let lo := play (synth n (even f)) s
    let toggled := play (flip n) lo
    let hi := play (synth n (odd f)) toggled
    obtain ⟨sign₁, acc₁⟩ := ih (even f) s (by omega)
    obtain ⟨sign₂, acc₂⟩ := flip_spec n lo j room
    obtain ⟨sign₃, acc₃⟩ := ih (odd f) toggled (by omega)
    obtain ⟨sign₄, acc₄⟩ := flip_spec n hi j room
    simp only [synth, play_append]
    constructor
    · show (play (flip n) hi j).negative = (s j).negative
      rw [sign₄, sign₃, sign₂, sign₁]
      simp only [hi, toggled, lo, bit, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · show (play (flip n) hi j).total = _
      rw [acc₄, acc₃, acc₂, acc₁, sign₂, sign₁, view_succ s j n room]
      simp only [toggled, lo, view_play, bit, combine]

/-! ## Broadcast the program, retaining the previous cursor for the next column. -/

private structure Packet where
  data : Reg
  cmd : Cmd := .wait
  saved : Bool := false
  deriving DecidableEq, Inhabited, Fintype

private def advance (left self : Packet) : Packet :=
  ⟨act left.cmd left.saved self.data, left.cmd, self.data.cursor⟩

def decoder : CellAutomaton Bool Bool where
  Q := Packet
  embed x := { data := { bit := x } }
  δ _ := advance
  project c := decide (c.data.total = 1)

private def command (code : List Cmd) (t : ℕ) := code[t]?.getD Cmd.wait

private def send (code : List Cmd) (t : ℕ) : Packet × Packet :=
  (default, { data := default, cmd := command code t })

private def state (code : List Cmd) (x : Fin r → Bool) (t : ℕ) :=
  play (code.take t) (fun j => { bit := x j })

private theorem state_succ (code : List Cmd) (x : Fin r → Bool) (t : ℕ) :
    state code x (t+1) = tick (state code x t) (command code t) := by
  by_cases active : t < code.length
  · rw [state, List.take_succ_eq_append_getElem active, play_append,
      command, List.getElem?_eq_getElem active]
    rfl
  · simp only [state, List.take_of_length_le (show code.length ≤ t+1 by omega),
      List.take_of_length_le (show code.length ≤ t by omega), command,
      List.getElem?_eq_none (show code.length ≤ t by omega)]
    rfl

private def frame (code : List Cmd) (x : Fin r → Bool) (j : Fin r) : ℕ → Packet
  | 0 => { data := { bit := x j } }
  | t+1 => ⟨state code x (t+1) j, command code t, (state code x t j).cursor⟩

private theorem frame_data (code : List Cmd) (x : Fin r → Bool) (j : Fin r) (t : ℕ) :
    (frame code x j t).data = state code x t j := by cases t <;> rfl

private theorem broadcast (code : List Cmd) (x : Fin r → Bool) (t : ℕ) (j : Fin r) :
    row decoder.δ (send code) (decoder.embed ∘ x) t j = frame code x j (t-j.val) := by
  induction t generalizing j with
  | zero => rw [Nat.zero_sub]; rfl
  | succ t ih =>
    change step (fun _ => advance) (send code t)
      (row decoder.δ (send code) (decoder.embed ∘ x) t) j = _
    simp only [step, neighbor, ih]
    by_cases arrived : j.val ≤ t
    · rw [Nat.succ_sub arrived, frame, state_succ, advance, frame_data, tick]
      split
      · next pos =>
        rw [show t-(⟨j.val-1, by omega⟩ : Fin r).val = t-j.val+1 by
          show t-(j.val-1) = _; omega, frame]
      · next first =>
        rw [show j.val = 0 by omega, Nat.sub_zero]
        rfl
    · have pos : 0 < j.val := by omega
      rw [dite_eq_left pos, show t-(⟨j.val-1, by omega⟩ : Fin r).val = 0 by
        show t-(j.val-1) = _; omega, show t-j.val = 0 by omega,
        show t+1-j.val = 0 by omega]
      rfl

/-- One fixed local rule handles all window sizes and all Boolean functions.
The boundary depends on the function, never on the stream or its length. -/
theorem realizes (b : ℕ) (f : Word Bool → Bool) {N : ℕ} (room : 7*2^b ≤ N+2*b+6) :
    ∃ wall, Realizes decoder wall N b f := by
  let values : Values := fun w => if f w then 1 else 0
  let code := synth b values
  have len : code.length ≤ N := by have := size b values; unfold code; omega
  refine ⟨send code, ?_⟩
  intro r stream j full
  let seed : Fin r → Reg := fun i => { bit := stream i }
  rw [broadcast, Nat.add_sub_cancel]
  change decide ((frame code stream j N).data.total = 1) = _
  rw [frame_data, state, List.take_of_length_le len]
  have value := (synthesis b values seed j full).2
  change decide ((play code seed j).total = 1) = _
  rw [value]
  change decide ((0 : Fin 3) + signed false (if f (Query.window b (List.ofFn stream) j.val)
    then 1 else 0) = 1) = _
  cases f (Query.window b (List.ofFn stream) j.val) <;> rfl

end CellularAutomata.Separation.Strip.Walsh
