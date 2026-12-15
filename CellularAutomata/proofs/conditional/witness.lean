import CellularAutomata.proofs.conditional.reader

/-!
# A single binary reversal test

Use one byte per input letter. Every cell has the same clock; after seven
startup ticks each residue class modulo eight simulates its own reader.
Only the class containing the origin is observed. The two messages in
flight are smaller than full states: three left bits and a five-bit
command with two bits of its right operand.
-/

namespace CellularAutomata.Separation.Target

private abbrev Frame := Fin 5 → Option Bool
private abbrev Left := Bool × Bool × Bool
private abbrev Driver := Fin 32 × Bool × Bool
private abbrev Packet := Left × Cell × Driver
private abbrev Memory := (Fin 7 × Frame) ⊕ ((Cell × Driver) ⊕ (Fin 7 × Packet))

private def digits (a b c d e : Bool) : Fin 32 :=
  ⟨16*a.toNat + 8*b.toNat + 4*c.toNat + 2*d.toNat + e.toNat, by
    have := Bool.toNat_le a
    have := Bool.toNat_le b
    have := Bool.toNat_le c
    have := Bool.toNat_le d
    have := Bool.toNat_le e
    omega⟩

private def collect (c r : Frame) : Frame :=
  Fin.cases (c 0) (fun i => r i.castSucc)

private def init (f : Frame) : State :=
  reader.embed ((f 0).map fun e => digits ((f 4).getD false) ((f 3).getD false)
    ((f 2).getD false) ((f 1).getD false) e)

private def left (l : Cell) : Left := (l.anchor, l.data, l.scratch)

private def unpackLeft (x : Left) : Cell :=
  { anchor := x.1, data := x.2.1, scratch := x.2.2 }

-- A command either copies a scratch/argument bit or emits the pair
-- (anchor,data). Probe it on zero registers to compute the two-bit effect.
private def effect (i : Fin 32) (r : Cell) :=
  let out := (entry i).2 {} {} r
  (out.scratch || out.arg || out.anchor, out.data)

private def unpackRight (x : Bool × Bool) : Cell :=
  { arg := x.1, anchor := x.1, data := x.2, scratch := x.1 }

private theorem operands (i : Fin 32) (l c r : Cell) :
    (entry i).2 (unpackLeft (left l)) c (unpackRight (effect i r)) = (entry i).2 l c r := by
  obtain ⟨origin,arg,anchor,data,scratch,term,fresh,answer⟩ := r
  fin_cases i <;> first | rfl | (cases arg <;> cases scratch <;> rfl)

private def driver (s : State) : Driver := (s.1, effect s.1 s.2.2)
private def sync (s : State) : Memory := .inr (.inl (s.2.1, driver s))
private def moving (i : Fin 7) (packet : Packet) : Memory := .inr (.inr (i,packet))

private def finish (packet : Packet) : Memory :=
  let op := packet.2.2.1
  let center := packet.2.1
  let next := (entry op).2 (unpackLeft packet.1) center (unpackRight packet.2.2.2)
  sync (op,next,center)

private def advance : Memory → Memory → Memory → Memory
  | _, .inl (i,c), .inl (_,r) =>
    let samples := collect c r
    if h : i.val+1 < 7 then .inl (⟨i.val+1,h⟩, samples) else sync (init samples)
  | .inr (.inl l), .inr (.inl c), .inr (.inl r) => moving 0 (left l.1, c.1, r.2)
  | .inr (.inr (_,l)), .inr (.inr (i,c)), .inr (.inr (_,r)) =>
    let packet := (l.1, c.2.1, r.2.2)
    if h : i.val+1 < 7 then moving ⟨i.val+1,h⟩ packet else finish packet
  | _, c, _ => c

/-- An ordinary binary radius-one CA, fixed without any collapse or
hardness assumption. Transit ticks retain the last synchronized answer. -/
def machine : CA_rt Bool where
  Q := Memory
  alphabetQ := by
    letI : DecidableEq ((Cell × Driver) ⊕ (Fin 7 × Packet)) := instDecidableEqSum
    exact { dec := instDecidableEqSum }
  embed a := .inl (0, fun _ => a)
  δ := advance
  project
    | .inr (.inl c) => c.1.answer
    | .inr (.inr (_,packet)) => packet.2.1.answer
    | .inl _ => false

theorem states : Fintype.card machine.Q = 1_869_477 := by
  change Fintype.card Memory = _
  simp only [Memory, Driver, Packet, Frame, Left, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_option, Fintype.card_bool, cell_card]
  decide

private theorem keep (i : Fin 32) (l c r : Cell) (yes : c.answer = true) :
    ((entry i).2 l c r).answer = true := by
  fin_cases i <;> first | exact yes | exact Bool.or_eq_true_iff.mpr (Or.inl yes)

/-- Acceptance persists at a cell, even for neighborhoods that are never reached. -/
theorem sticky (l c r : machine.Q) (yes : machine.project c = true) :
    machine.project (machine.δ l c r) = true := by
  change Memory at l c r
  rcases c with (_ | (c | ⟨i,p⟩))
  · cases yes
  · rcases l with (_ | (_ | _)) <;> rcases r with (_ | (_ | _)) <;> exact yes
  · rcases l with (_ | (_ | ⟨_,l⟩)) <;> rcases r with (_ | (_ | ⟨_,r⟩)) <;> try exact yes
    change machine.project (if h : i.val+1 < 7 then moving ⟨i.val+1,h⟩ (l.1,p.2.1,r.2.2)
      else finish (l.1,p.2.1,r.2.2)) = true
    split
    · exact yes
    · exact keep _ _ _ _ yes

section Clock

variable (w : Word Bool)

private def samples (t : ℕ) (p : ℤ) : Frame := fun i =>
  word_to_config w (p + min t i.val)

private theorem collect_samples (t : ℕ) (p : ℤ) :
    collect (samples w t p) (samples w t (p+1)) = samples w (t+1) p := by
  funext i
  cases i using Fin.cases with
  | zero => simp [collect, samples]
  | succ i =>
    simp only [collect, Fin.cases_succ, samples, Fin.val_castSucc, Fin.val_succ]
    congr 1
    omega

private theorem startup (t : ℕ) (early : t ≤ 7) (p : ℤ) :
    machine.nextt w t p = if h : t < 7 then Sum.inl (⟨t,h⟩, samples w t p)
      else sync (init (samples w t p)) := by
  induction t generalizing p with
  | zero =>
    have initial : samples w 0 p = fun _ => word_to_config w p := by
      funext i
      simp [samples]
    rw [dite_eq_left (by decide), initial]
    rfl
  | succ t ih =>
    have before : t < 7 := by omega
    rw [CellAutomaton.nextt_succ, CellAutomaton.next_apply]
    simp only [ih (by omega), dite_eq_left before]
    change (if h : t+1 < 7 then Sum.inl (⟨t+1,h⟩, collect (samples w t p) (samples w t (p+1)))
      else sync (init (collect (samples w t p) (samples w t (p+1))))) = _
    rw [collect_samples]

private def lane (s : Config State) (d : ℕ) (p : ℤ) : Packet :=
  (left (s (p-d)).2.1, (s p).2.1, driver (s (p+d)))

private theorem propagate (s : Config State) (d : ℕ) (p : ℤ) :
    ((lane s d (p-1)).1, (lane s d p).2.1, (lane s d (p+1)).2.2) = lane s (d+1) p := by
  simp only [lane, show p-1-d = p-↑(d+1) by omega, show p+1+d = p+↑(d+1) by omega]

variable {w} {s : Config State} {t : ℕ}

private theorem transit (ready : ∀ p, machine.nextt w t p = sync (s p))
    (j : ℕ) (bound : j ≤ 7) (p : ℤ) :
    machine.nextt w (t+(j+1)) p = if h : j < 7 then moving ⟨j,h⟩ (lane s (j+1) p)
      else finish (lane s (j+1) p) := by
  induction j generalizing p with
  | zero =>
    rw [CellAutomaton.nextt_succ, CellAutomaton.next_apply, ready, ready, ready]
    rfl
  | succ j ih =>
    have before : j < 7 := by omega
    rw [← Nat.add_assoc t (j+1) 1, CellAutomaton.nextt_succ, CellAutomaton.next_apply]
    simp only [ih (by omega), dite_eq_left before]
    rw [← propagate s (j+1) p]
    rfl

private theorem period (ready : ∀ p, machine.nextt w t p = sync (s p)) (p : ℤ) :
    machine.nextt w (t+8) p = sync (reader.δ (s (p-8)) (s p) (s (p+8))) := by
  rw [transit ready 7 le_rfl, dite_eq_right (by decide)]
  simp only [finish, lane, driver, operands]
  rfl

end Clock

/-! ## Aligning the reader with the reversed bit stream -/

abbrev Nibble := (Bool × Bool) × (Bool × Bool)
abbrev Byte := Nibble × Nibble

def flatten (w : Word Byte) : Word Bool := Blocks.expand (Blocks.expand (Blocks.expand w))

def address (x : Byte) : Fin 32 :=
  digits x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2

private theorem covers : Function.Surjective address := by
  have all : ∀ i : Fin 32, ∃ a b c d e : Bool,
      address (((false,false),(false,a)),((b,c),(d,e))) = i := by decide
  intro i
  obtain ⟨a,b,c,d,e,h⟩ := all i
  exact ⟨_, h⟩

private theorem aligned (w : Word Byte) (p : ℤ) :
    init (samples (flatten w).reverse 7 (8*p)) =
      (reader.map_embed address).embed (word_to_config w.reverse p) := by
  let signal := word_to_config (flatten w).reverse
  change reader.embed ((signal (8*p+0)).map fun e => digits ((signal (8*p+4)).getD false)
    ((signal (8*p+3)).getD false) ((signal (8*p+2)).getD false) ((signal (8*p+1)).getD false) e) =
    reader.embed ((word_to_config w.reverse p).map address)
  apply congrArg reader.embed
  dsimp only [signal, flatten]
  rw [add_zero, show 8*p+4 = 2*(2*(2*p+1)) by omega,
    show 8*p+3 = 2*(2*(2*p)+1)+1 by omega, show 8*p+2 = 2*(2*(2*p)+1) by omega,
    show 8*p = 2*(2*(2*p)) by omega]
  simp only [(Blocks.reversed_pair _ _).1, (Blocks.reversed_pair _ _).2]
  cases word_to_config w.reverse p <;> rfl

-- Every residue class runs, but only multiples of eight have to decode
-- the intended input. No synchronizing marks occur in the binary word.
private theorem simulated (w : Word Byte) (t : ℕ) :
    ∃ s : Config State, (∀ p, machine.nextt (flatten w).reverse (8*t+7) p = sync (s p)) ∧
      ∀ p : ℤ, s (8*p) = (reader.map_embed address).nextt w.reverse t p := by
  induction t with
  | zero =>
    refine ⟨fun p => init (samples (flatten w).reverse 7 p), ?_, aligned w⟩
    intro p
    rw [startup _ _ (by decide), dite_eq_right (by decide)]
  | succ t ih =>
    obtain ⟨s, ready, same⟩ := ih
    refine ⟨fun p => reader.δ (s (p-8)) (s p) (s (p+8)), ?_, ?_⟩
    · intro p
      rw [show 8*(t+1)+7 = 8*t+7+8 by omega]
      exact period ready p
    · intro p
      show reader.δ (s (8*p-8)) (s (8*p)) (s (8*p+8)) = _
      rw [CellAutomaton.nextt_succ, CellAutomaton.next_apply, show 8*p-8 = 8*(p-1) by omega,
        show 8*p+8 = 8*(p+1) by omega, same, same, same]
      rfl

/-- The reversal is deliberate: the low five bits of each byte arrive
least significant first, and the byte order is reversed as well. -/
theorem endpoint (w : Word Byte) (pos : 0 < w.length) :
    machine.accepts (flatten w).reverse = (reader.map_embed address).accepts w.reverse := by
  have size : (flatten w).length = 8*w.length := by
    simp only [flatten, Blocks.length]
    omega
  obtain ⟨s, ready, same⟩ := simulated w (w.length-1)
  show machine.project (machine.nextt (flatten w).reverse ((flatten w).reverse.length-1) 0) =
    reader.project ((reader.map_embed address).nextt w.reverse (w.reverse.length-1) 0)
  rw [List.length_reverse, List.length_reverse, show (flatten w).length-1 = 8*(w.length-1)+7
    by omega, ready, ← same, mul_zero]
  rfl

private theorem pack_bytes (C : CA_rt Bool) :
    ∃ D : CA_rt Byte, ∀ w : Word Byte, 0 < w.length → D.accepts w = C.accepts (flatten w) := by
  obtain ⟨pairs, two⟩ := Blocks.pack C
  obtain ⟨nibbles, four⟩ := Blocks.pack pairs
  obtain ⟨bytes, eight⟩ := Blocks.pack nibbles
  refine ⟨bytes, ?_⟩
  intro w pos
  rw [eight w pos, four _ (by rw [Blocks.length]; omega),
    two _ (by rw [Blocks.length, Blocks.length]; omega)]
  rfl

/-- A total binary language, not a promise about valid encodings. -/
def language : Language Bool := Language.rev machine.L

/-- The test language is a left ideal: any prefix may be prepended. -/
theorem prepend (u w : Word Bool) (yes : w ∈ language) : u ++ w ∈ language := by
  have pos : 0 < w.reverse.length := by
    cases w with
    | nil => cases (show false = true from yes)
    | cons _ _ => simp
  let input := w.reverse ++ u.reverse
  have later (t : ℕ) (ht : w.reverse.length-1 ≤ t) :
      machine.project (machine.nextt input t 0) = true := by
    induction t, ht using Nat.le_induction with
    | base =>
      unfold input
      rw [LCellAutomaton.scan_temporal_independence_at_0 _ _ _ _ (by omega)]
      exact yes
    | succ t _ ih =>
      rw [CellAutomaton.nextt_succ, CellAutomaton.next_apply]
      exact sticky _ _ _ ih
  show machine.accepts (u ++ w).reverse = true
  rw [List.reverse_append]
  exact later (input.length-1) (by simp [input]; omega)

theorem linear : language ∈ ℒ (CA_lt Bool) :=
  ca_2n_subset_ca_lt (ca_rt_rev_subset_ca_2n ⟨machine.L, ⟨machine,rfl⟩, rfl⟩)

/-! ## A fixed projection from every binary LT language -/

def bit (b : Bool) : Byte := (((false,false),(false,false)),((false,false),(false,b)))
def pin : Byte := (((false,false),(false,false)),((false,false),(true,false)))

/-- Only the header depends on the source language. Each input bit occupies
the low bit of a byte, in order, followed by the fixed byte `00000010`. -/
def Reduces (A B : Language Bool) : Prop :=
  ∃ front : ℕ → Word Byte, Header.Pattern front ∧ ∀ r (w : Word Bool), w.length ≤ r →
    (flatten (front r ++ w.map bit ++ [pin]) ∈ B ↔ w ∈ A)

theorem complete {A : Language Bool} (lt : A ∈ ℒ (CA_lt Bool)) : Reduces A language := by
  obtain ⟨L, native, compiled⟩ := Reversal.compile lt
  obtain ⟨header, pattern, runs⟩ := program L native
  let encode := Function.invFun address
  refine ⟨_, pattern.map encode, ?_⟩
  intro r w fits
  let tape := (header r).map encode ++ w.map bit ++ [pin]
  have decode : tape.map address = header r ++ w.map argument ++ [2] := by
    have inverse : address ∘ encode = id := funext (Function.rightInverse_invFun covers)
    have bits : address ∘ bit = argument := by funext b; cases b <;> rfl
    simp only [tape, List.map_append, List.map_map, inverse, List.map_id, bits,
      List.map_cons, List.map_nil]
    rfl
  show machine.accepts (flatten tape).reverse = true ↔ w ∈ A
  rw [endpoint tape (by simp [tape]), show (reader.map_embed address).accepts _ = _ from
    Bool.eq_iff_iff.mpr (map_embed_L reader address tape.reverse), List.map_reverse, decode, runs]
  exact (compiled r).2 w fits

/-- Packing, fixed right quotient and patterned header removal suffice.
In particular the reduction does not need a real-time length oracle. -/
theorem Reduces.rt {A B : Language Bool} (reduction : Reduces A B) (rt : B ∈ ℒ (CA_rt Bool)) :
    A ∈ ℒ (CA_rt Bool) := by
  obtain ⟨C, rfl⟩ := rt
  obtain ⟨front, pattern, correct⟩ := reduction
  obtain ⟨D, packed⟩ := pack_bytes C
  obtain ⟨E, cutoff, erase⟩ := pattern.remove (D.rightQuotientLetter pin)
  apply MarkedPrefix.ca_rt_of_eventual_agreement (E.map_embed bit) A cutoff
  intro w long
  obtain ⟨r, fits, erased⟩ := erase (w.map bit) (by simpa)
  rw [List.length_map] at fits
  rw [map_embed_L]
  calc
    _ ↔ _ := Bool.eq_iff_iff.mp erased
    _ ↔ D.accepts (front r ++ w.map bit ++ [pin]) = true :=
      CA_rt.rightQuotientLetter_spec D _ _
    _ ↔ w ∈ A := by rw [packed _ (by simp)]; exact correct r w fits

/-- It suffices to reverse this particular real-time CA. -/
theorem binary_iff : ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ language ∈ ℒ (CA_rt Bool) := by
  constructor
  · intro collapse
    rw [collapse]
    exact linear
  · intro h
    exact Set.Subset.antisymm ca_rt_subset_ca_lt fun _ linear => (complete linear).rt h

theorem strict_iff : ℒ (CA_rt Bool) ⊂ ℒ (CA_lt Bool) ↔ language ∉ ℒ (CA_rt Bool) :=
  ⟨fun strict h => strict.ne (binary_iff.mpr h),
    fun hard => ssubset_of_subset_of_ne ca_rt_subset_ca_lt (fun h => hard (binary_iff.mp h))⟩

end CellularAutomata.Separation.Target
