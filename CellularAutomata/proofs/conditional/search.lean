import CellularAutomata.proofs.conditional.binary
import CellularAutomata.proofs.conditional.catalog
import CellularAutomata.proofs.conditional.skew

/-!
# One fixed real-time trace evaluates every sliding window

    pin | request^b | given bits | padding | instructions | catalogue

Only requests read the reversed track. The pin skips the newest letter,
so each full window is reported one tick later. A catalogue is one
special case: at each separator we read the corresponding witness.
The eliminating machine is chosen *before* all programs and streams.
-/

namespace CellularAutomata.Separation

inductive Token where
  | fixed (cell : Cell) (op : Op)
  | request
  | send (symbol : Option Bool)
  deriving DecidableEq, Inhabited, Fintype

namespace Query

open Token

private def pin : Cell := { origin := true }
private def arg (v : Bool) : Cell := { arg := v }

def leader (b : ℕ) : Word Token := fixed pin idle :: List.replicate b request
def given (v : Bool) := fixed (arg v) idle
def readGiven : Token → Bool
  | fixed c _ => c.arg
  | _ => false

def script (code : Code) : Word Token :=
  List.replicate (code.length+1) (fixed {} idle) ++ (Skew.spaced code).map (fixed {})

def body (b : ℕ) (code : Code) (h : Word Bool) :=
  leader b ++ h.map given ++ script code

def word (b : ℕ) (code : Code) (h : Word Bool) (suffix : Catalog) :=
  body b code h ++ suffix.map send

@[simp] theorem leader_length (b : ℕ) : (leader b).length = b+1 := by simp [leader]

@[simp] theorem script_length (code : Code) : (script code).length = 3*code.length+1 := by
  simp [script]; omega

@[simp] theorem body_length (b : ℕ) (code : Code) (h : Word Bool) :
    (body b code h).length = b+h.length+3*code.length+2 := by simp [body]; omega

private def bit : Token → Bool
  | send value => value.getD false
  | _ => false

private def cell : Token → Cell
  | fixed c _ => c
  | _ => {}

private def command : Token → Op
  | fixed _ op => op
  | _ => idle

private def decode (p : Token × Token) : Cell × Op :=
  ((match p.1 with
    | request => arg (bit p.2)
    | a => cell a), command p.1)

private def picked (b : ℕ) (z : Word Token) := (z.tail.take b).map bit

private theorem commands (b : ℕ) (code : Code) (h : Word Bool) (suffix : Catalog)
    (z : Word Token) (size : z.length = (word b code h suffix).length) :
    (((word b code h suffix ⨂ z).map decode).map Prod.snd) =
      List.replicate (1+b+h.length+(code.length+1)) idle ++ Skew.spaced code ++
        List.replicate suffix.length idle := by
  rw [List.map_map, show Prod.snd ∘ decode = command ∘ Prod.fst by rfl, ← List.map_map,
    List.map_fst_zip size.ge]
  simp only [word, body, leader, given, script, List.replicate_add, command, Function.comp_def,
    List.append_assoc, List.map_append, List.map_cons, List.map_map, List.map_replicate,
    List.map_const', List.replicate_one, List.cons_append, List.nil_append]
  rw [show (fun x : Op => x) = id by rfl, List.map_id]

private def readCell := Prod.fst ∘ decode

private theorem pick_cells (b : ℕ) (rest z : Word Token) (room : b ≤ z.length) :
    (((List.replicate b request ++ rest) ⨂ z).map readCell) =
      ((z.take b).map bit).map arg ++ (rest ⨂ z.drop b).map readCell := by
  induction b generalizing z with
  | zero => simp
  | succ b ih =>
    cases z with
    | nil => simp at room
    | cons a z =>
      rw [List.replicate_succ, List.cons_append, List.zip_cons_cons, List.map_cons,
        ih z (by simpa using room)]
      rfl

private theorem plain_cells (h : Word Bool) (code : Code) (suffix : Catalog) (z : Word Token)
    (size : (h.map given ++ script code ++ suffix.map send).length ≤ z.length) :
    (((h.map given ++ script code ++ suffix.map send) ⨂ z).map readCell) =
      h.map arg ++ List.replicate ((script code).length+suffix.length) ({} : Cell) := by
  let rest := h.map given ++ script code ++ suffix.map send
  have quiet : request ∉ rest := by simp [rest, script, given]
  have fixedData : (rest ⨂ z).map readCell = (rest ⨂ z).map (cell ∘ Prod.fst) := by
    apply List.map_congr_left
    rintro ⟨a,d⟩ ha
    have mem := (List.of_mem_zip ha).1
    cases a with
    | fixed _ _ => rfl
    | request => exact (quiet mem).elim
    | send _ => rfl
  rw [fixedData, ← List.map_map, List.map_fst_zip size]
  simp only [script, List.map_append, List.map_replicate, List.map_map, Function.comp_def,
    given, cell, List.map_const', List.length_append, List.length_replicate, List.length_map,
    List.replicate_add, List.append_assoc]

private theorem cells (b : ℕ) (code : Code) (h : Word Bool) (suffix : Catalog)
    (z : Word Token) (size : z.length = (word b code h suffix).length) :
    (((word b code h suffix ⨂ z).map decode).map Prod.fst) =
      pin :: ((picked b z ++ h).map arg ++
        List.replicate ((script code).length+suffix.length) ({} : Cell)) := by
  simp only [word, body, leader, List.cons_append, List.length_cons, List.length_append,
    List.length_replicate, List.length_map, List.append_assoc] at size
  cases z with
  | nil => simp at size
  | cons a z =>
    rw [List.map_map]
    change ((word b code h suffix ⨂ a :: z).map readCell) = _
    simp only [word, body, leader, List.cons_append, List.append_assoc, List.zip_cons_cons,
      List.map_cons]
    simp only [List.length_cons] at size
    have space : (h.map given ++ script code ++ suffix.map send).length ≤ (z.drop b).length := by
      simp only [List.length_append, List.length_map, List.length_drop]
      omega
    rw [pick_cells b _ z (by omega), ← List.append_assoc (h.map given),
      plain_cells h code suffix _ space]
    simp only [picked, List.tail_cons, List.map_append, List.append_assoc]
    rfl

private theorem seed (w : Skew.Tape) (input : Word Bool) (n : ℕ)
    (data : w.map Prod.fst = pin :: (input.map arg ++ List.replicate n ({} : Cell))) :
    Skew.seed w = start input := by
  funext p
  rw [Skew.seed, data]
  by_cases hp : 0 ≤ p
  · lift p to ℕ using hp
    have lookup (v : List Cell) : word_to_config v p = v[p]? := by
      by_cases h : p < v.length
      · rw [word_to_config_natcast_eq h, List.getElem?_eq_getElem h]
      · rw [word_to_config_apply, dif_neg (by omega), List.getElem?_eq_none (by omega)]
    rw [lookup]
    cases p with
    | zero => rfl
    | succ p =>
      rw [List.getElem?_cons_succ, List.getElem?_append, List.length_map]
      by_cases h : p < input.length
      · simp [h, start, arg]; omega
      · simp [h, List.getElem?_replicate, start, show (p : ℤ) + 1 ≠ 0 by omega]
        split <;> rfl
  · simp [word_to_config_apply, hp, start, show p ≠ 0 by omega, show ¬0 < p by omega]

private def evaluator := Skew.machine.map_embed decode

/-- One fixed language on *all* token strings, without a well-formedness
promise. Pair each token with its mirror image and run the array. -/
def protocol : Language Token := {w | evaluator.accepts (w ⨂ w.reverse) = true}

theorem protocol_lt : protocol ∈ ℒ (CA_lt Token) := by
  apply ca_2n_subset_ca_lt
  apply ca_2n_proper_subset_ca_2n
  apply RunAfterNTimeAdvice.advised_ca_rt_subset_ca_2n_proper _ reverseAtN
  exact ⟨⟨evaluator⟩, rfl⟩

private theorem evaluate (b : ℕ) (code : Code) (h : Word Bool) (suffix : Catalog)
    (z : Word Token) (size : z.length = (word b code h suffix).length) :
    evaluator.accepts (word b code h suffix ⨂ z) = eval code (picked b z ++ h) := by
  calc
    _ = Skew.machine.accepts ((word b code h suffix ⨂ z).map decode) :=
      Bool.eq_iff_iff.mpr (map_embed_L _ _ _)
    _ = _ := by
      rw [Skew.endpoint _ _ code _ (commands b code h suffix z size) (by omega),
        seed _ _ _ (cells b code h suffix z size)]
      rfl

/-- With no requests, all inputs to the array are on one ordinary track. -/
def plain (a : Token) := decode (a,a)

theorem plain_spec (code : Code) (h : Word Bool) :
    Skew.machine.accepts ((body 0 code h).map plain) = eval code h := by
  let input := word 0 code h []
  rw [show body 0 code h = input by simp [input, word],
    show plain = decode ∘ (fun a => (a,a)) by rfl, ← List.map_map,
    FiniteStateTransducer.zip_with_eq]
  calc
    _ = evaluator.accepts (input ⨂ input) := Bool.eq_iff_iff.mpr (map_embed_L _ _ _).symm
    _ = eval code (picked 0 input ++ h) := evaluate 0 code h [] input rfl
    _ = eval code h := rfl

private theorem exposed {b : ℕ} (code : Code) (h seen : Word Bool) (full : b ≤ seen.length)
    (pre : Catalog) (last : Option Bool) :
    picked b (word b code h (pre ++ (seen.map some ++ [last]))).reverse = seen.reverse.take b := by
  simp only [word, picked, List.map_append, List.reverse_append, List.map_cons, List.map_nil,
    List.reverse_singleton, List.cons_append, List.nil_append, List.tail_cons, List.append_assoc,
    List.map_map]
  rw [List.take_append_of_le_length (by simpa using full), ← List.map_reverse, ← List.map_take,
    List.map_map]
  exact List.map_id _

/-- At stream index `i`, skip that bit and read the preceding `b` bits newest first. -/
def window (b : ℕ) (stream : Word Bool) (i : ℕ) := (stream.take i).reverse.take b

private theorem exposed_window (b : ℕ) (code : Code) (h stream : Word Bool) (i : ℕ)
    (full : b ≤ i) (available : i < stream.length) :
    picked b (word b code h ((stream.map some).take (i+1))).reverse = window b stream i := by
  rw [← List.map_take, List.take_succ_eq_append_getElem available]
  rw [List.map_append]
  exact exposed code h (stream.take i) (by simp; omega) [] (some stream[i])

end Query

open Query in
/-- All answers occur in the *same* unadvised run, even for overlapping windows. -/
def Sliding (C : CA_rt Token) : Prop :=
  ∀ (b : ℕ) (code : Code) (h stream : Word Bool) (i : ℕ), b ≤ i → i < stream.length →
    C.project (C.nextt (body b code h ++ stream.map (Token.send ∘ some))
      ((body b code h).length+i) 0) = eval code (window b stream i ++ h)

/-- A contiguous interval of generations in one ordinary, unadvised run. -/
def Hits {α : Type} (C : CA_rt α) (w : Word α) (first count : ℕ) : Prop :=
  ∃ j < count, C.project (C.nextt w (first+j) 0) = true

open Query in
def Search (C : CA_rt Token) : Prop :=
  ∀ (b : ℕ) (code : Code) (h : Word Bool),
    Hits C (word b code h (catalog b)) ((body b code h).length-1) ((catalog b).length+1) ↔
    ∃ y : Word Bool, y.length = b ∧ eval code (y ++ h) = true

namespace Query

private def Pointwise (C : CA_rt Token) : Prop :=
  ∀ (b : ℕ) (code : Code) (h : Word Bool) (suffix : Catalog) (j : ℕ), j ≤ suffix.length →
    C.project (C.nextt (word b code h suffix) ((body b code h).length-1+j) 0) =
      eval code (picked b (word b code h (suffix.take j)).reverse ++ h)

private theorem pointwise {C : CA_rt Token}
    (eliminate : ∀ w : Word Token, 0 < w.length →
      C.accepts w = evaluator.accepts (w ⨂ w.reverse)) : Pointwise C := by
  intro b code h suffix j hj
  let front := word b code h (suffix.take j)
  have len : front.length = (body b code h).length+j := by
    simp only [front, word, List.length_append, List.length_map, List.length_take, min_eq_left hj]
  have full : word b code h suffix = front ++ (suffix.drop j).map Token.send := by
    rw [show front = body b code h ++ (suffix.take j).map Token.send by rfl,
      List.append_assoc, ← List.map_append, List.take_append_drop]; rfl
  have pos : 0 < (body b code h).length := by simp
  calc
    _ = C.accepts front := by
      rw [full, show (body b code h).length-1+j = front.length-1 by omega,
        LCellAutomaton.scan_temporal_independence_at_0 _ _ _ _ (by omega)]
      rfl
    _ = evaluator.accepts (front ⨂ front.reverse) := eliminate _ (by omega)
    _ = _ := evaluate _ _ _ _ _ List.length_reverse

private theorem sliding {C : CA_rt Token} (all : Pointwise C) : Sliding C := by
  intro b code h stream i full available
  have answer := all b code h (stream.map some) (i+1) (by simpa using available)
  have pos : 0 < (body b code h).length := by simp
  rw [exposed_window b code h stream i full available,
    show (body b code h).length-1+(i+1) = (body b code h).length+i by omega,
    word, List.map_map] at answer
  exact answer

/-- Only sample at separators: intermediate generations need not be answers. -/
def Ordered (C : CA_rt Token) : Prop :=
  ∀ (b : ℕ) (code : Code) (h y : Word Bool), y.length = b →
    ∀ pre post : Catalog, let front := pre ++ (y.reverse.map some ++ [none])
    C.project (C.nextt (word b code h (front ++ post))
      ((body b code h).length-1+front.length) 0) = eval code (y ++ h)

private theorem ordered {C : CA_rt Token} (all : Pointwise C) : Ordered C := by
  intro b code h y hy pre post front
  rw [all b code h _ _ (by simp), List.take_left, exposed code h y.reverse (by simp [hy]) pre none,
    List.reverse_reverse, List.take_of_length_le hy.le]

private theorem search {C : CA_rt Token} (all : Pointwise C) : Search C := by
  intro b code h
  let value := fun j => picked b (word b code h ((catalog b).take j)).reverse
  have answer := all b code h (catalog b)
  constructor
  · rintro ⟨j,hj,hit⟩
    show ∃ y : Word Bool, y.length = b ∧ eval code (y ++ h) = true
    refine ⟨value j, ?_, (answer j (by omega)).symm.trans hit⟩
    simp only [value, picked, word, List.length_map, List.length_take, List.length_tail,
      List.length_reverse, List.length_append, body_length]
    omega
  · rintro ⟨y,hy,sat⟩
    obtain ⟨pre,post,blocks⟩ := catalog_covers y hy
    let front := pre ++ (y.reverse.map some ++ [none])
    rw [blocks]
    exact ⟨front.length, Nat.lt_succ_of_le (by simp [front]),
      (ordered all b code h y hy pre post).trans sat⟩

theorem ordered_and_search_of_binary (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    ∃ C : CA_rt Token, Ordered C ∧ Search C := by
  obtain ⟨C, eliminate⟩ := Blocks.reverse_of_binary Token collapse evaluator
  have all := pointwise eliminate
  exact ⟨C, ordered all, search all⟩

theorem ordered_of_binary (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    ∃ C : CA_rt Token, Ordered C := by
  obtain ⟨C, ordered, _⟩ := ordered_and_search_of_binary collapse
  exact ⟨C, ordered⟩

theorem sliding_and_search_of_binary (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    ∃ C : CA_rt Token, Sliding C ∧ Search C := by
  obtain ⟨C, eliminate⟩ := Blocks.reverse_of_binary Token collapse evaluator
  have all := pointwise eliminate
  exact ⟨C, sliding all, search all⟩

theorem sliding_of_protocol (h : protocol ∈ ℒ (CA_rt Token)) :
    ∃ C : CA_rt Token, Sliding C := by
  obtain ⟨C, spec⟩ := h
  exact ⟨C, sliding (pointwise fun w _ => Bool.eq_iff_iff.mpr (Set.ext_iff.mp spec.symm w))⟩

theorem search_of_binary (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) :
    ∃ C : CA_rt Token, Search C := by
  obtain ⟨C, _, searches⟩ := sliding_and_search_of_binary collapse
  exact ⟨C, searches⟩

end Query
end CellularAutomata.Separation
