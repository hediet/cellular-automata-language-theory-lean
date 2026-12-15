import CellularAutomata.proofs.conditional.orbitLandmarks
import CellularAutomata.proofs.conditional.orbitRegisters

/-! The raw jump reads a circuit's actual gate list. Registers hold
`seed bits | stopped | circuit state | return label`. Keep the original
label until a hit so that a timeout implements the required self-loop. -/

namespace CellularAutomata.Separation.Orbit.Raw
open Cslib Circuits Complexity Turing.MultiTapeTM Landmarks Registers
noncomputable section

variable {s h v u : ℕ}

theorem flatten_fields {X : Type} (write : X ↪ BitString s) (fit : s ≤ h+v) (x : X) :
    flatten (fields write fit x) = pad (h+v) (List.ofFn (write x)) := by
  have merge (z : BitString (h+v)) :
      flatten ((Fin.appendEquiv h v).symm z) = List.ofFn z := by
    unfold flatten
    rw [← List.ofFn_fin_append]
    exact congrArg List.ofFn ((Fin.appendEquiv h v).apply_symm_apply z)
  change flatten ((Fin.appendEquiv h v).symm (BitString.zeroExtend (write x))) = _
  rw [merge, pad, ← BitString.ofFn_ofList_eq_take]
  apply congrArg List.ofFn
  funext i
  simp [BitString.zeroExtend, BitString.ofList, List.getElem?_ofFn]
  split <;> rfl

def split (fit : s ≤ h+v) := fields (Function.Embedding.refl (BitString s)) fit

def restore (s n : ℕ) (fallback word : List Bool) :=
  if pad n (word.take s) = word then word.take s else fallback

private theorem project (fit : s ≤ h+v) (z : BitString s) :
    (flatten (split fit z)).take s = List.ofFn z := by
  rw [split, flatten_fields, pad, List.take_take, min_eq_left fit]
  simpa only [List.length_ofFn, Function.Embedding.refl_apply] using List.take_left (l₁ := List.ofFn z)
    (l₂ := List.replicate (h+v) false)

private theorem restore_spec (fit : s ≤ h+v) (x y : BitString s)
    (data : List Bool) (z : Label (2^u) v) :
    restore s (h+v) (List.ofFn x)
      (rebuild u h v data (pad (h+v) (List.ofFn x)) (pad (h+v) (List.ofFn y)) (label z)) =
      List.ofFn (decode (split fit) (bank h v data) x y z) := by
  have flat (a : BitString s) : flatten (split fit a) = pad (h+v) (List.ofFn a) :=
    flatten_fields _ _ _
  rw [← flat x, ← flat y]
  apply decode_spec (split fit) x List.ofFn (restore s (h+v) (List.ofFn x))
  · intro a
    rw [restore, project, flat, ite_eq_left rfl]
  · intro p miss
    rw [restore, ite_eq_right]
    intro eq
    have len : ((flatten p).take s).length = s := by simp [flatten, min_eq_left fit]
    refine miss ⟨BitString.ofList s ((flatten p).take s), flatten_injective ?_⟩
    rw [flat, BitString.ofFn_ofList len, eq]

abbrev Args := (ℕ × ℕ × ℕ) × Instance
abbrev argsEnc := encProd (encProd encUnary (encProd encUnary encUnary)) encoding

def size (u : ℕ) (a : Args) :=
  a.1.2.2 + (1 + (a.2.1 + (u+a.1.2.1+2)))

def frame (data : List Bool) (stop : Bool) (x : BitString s) (z : Label (2^u) v) :=
  data ++ (stop :: (List.ofFn x ++ label z))

def init (u : ℕ) (a : Args) (xs : List Bool) :=
  let (h,v,g) := a.1
  let p := a.2
  let data := xs.take g
  let z := xs.drop g
  let start := List.ofFn p.2.2.1
  let target := List.ofFn p.2.2.2
  let raw := rebuild u h v data (pad (h+v) start) (pad (h+v) target) z
  let state := restore p.1 (h+v) start raw
  let done := decide (state = target)
  data ++ (done :: (state ++ if done then List.replicate (u+v+2) false else z))

def step (u : ℕ) (a : Args) (xs : List Bool) :=
  let (h,v,g) := a.1
  let p := a.2
  if xs.getD g false then xs else
  let data := xs.take g
  let state := xs.drop (g+1)
  let next := evalCircuitOutputs p.2.1.code (state.take p.1)
  let padded := pad (h+v) next
  let hit := check u h v data (padded.take h) (padded.drop h) (decide (next = List.ofFn p.2.2.2))
  data ++ (decide (hit ≠ []) :: (next ++ if hit = [] then state.drop p.1 else hit))

private theorem read_instance :
    ComputableInPolyTime (fun p : Instance =>
        ((p.1,p.2.1.code),List.ofFn p.2.2.1,List.ofFn p.2.2.2)) encoding
      (encProd (encProd encUnary Boolean.encCode) (encProd encBits encBits)) :=
  .of_eq fun _ => rfl

private theorem size_poly (u : ℕ) : ComputableInPolyTime (size u) argsEnc encUnary := by
  have width := (read_instance.comp (ComputableInPolyTime.snd _ _)).fst'.fst'
    (encIn := argsEnc)
  unfold size
  polytime

def initCode (u : ℕ) : Registers.Routine argsEnc
    (fun a => a.1.2.2 + (u+a.1.2.1+2)) (size u) (init u) := by
  apply Classical.choice
  apply build (by polytime) (size_poly u)
  have raw := read_instance.comp (ComputableInPolyTime.snd _ _ |>.comp
    (ComputableInPolyTime.fst argsEnc encBits))
  have width := raw.fst'.fst'
  have start := raw.snd'.fst'
  have target := raw.snd'.snd'
  unfold init restore pad
  polytime

def stepCode (u : ℕ) : Registers.Routine argsEnc (size u) (size u) (step u) := by
  apply Classical.choice
  apply build (size_poly u) (size_poly u)
  have raw := read_instance.comp (ComputableInPolyTime.snd _ _ |>.comp
    (ComputableInPolyTime.fst argsEnc encBits))
  have width := raw.fst'.fst'
  have circuit := raw.fst'.snd'
  have target := raw.snd'.snd'
  unfold step pad
  polytime

variable (fit : s ≤ h+v) (data : List Bool) (f : Circuit Boolean.signature s s)
  (x y : BitString s)

def args (h v g : ℕ) (f : Circuit Boolean.signature s s) (x y : BitString s) : Args :=
  ((h,v,g),⟨s,f,x,y⟩)

private theorem frame_size (z : Label (2^u) v) (done : Bool) (a : BitString s) :
    (frame data done a z).length = size u (args h v data.length f x y) := by
  simp only [frame, label, args, size, List.length_append, List.length_cons, List.length_ofFn]
  omega

private theorem init_spec (z : Label (2^u) v) :
    let a := decode (split fit) (bank h v data) x y z
    init u (args h v data.length f x y) (data ++ label z) =
      frame data (decide (a = y)) a (if a = y then none else z) := by
  simp only [init, args, List.take_left, List.drop_left, restore_spec fit, frame,
    List.ofFn_injective.eq_iff, decide_eq_true_eq]
  split <;> simp [label_accept]

private theorem step_spec (a : BitString s) (z : Label (2^u) v) :
    let b := f.eval Boolean.interpretation a
    let hit := mark (split fit) (bank (R := 2^u) h v data) y b
    step u (args h v data.length f x y) (frame data false a z) =
      frame data hit.isSome b (hit.getD z) := by
  let b := f.eval Boolean.interpretation a
  have cut : (List.ofFn a ++ label z).take s = List.ofFn a := by
    simpa only [List.length_ofFn] using List.take_left (l₁ := List.ofFn a) (l₂ := label z)
  have rest : (List.ofFn a ++ label z).drop s = label z := by
    simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn a) (l₂ := label z)
  have flat : pad (h+v) (List.ofFn b) =
      List.ofFn (split fit b).1 ++ List.ofFn (split fit b).2 :=
    (flatten_fields (Function.Embedding.refl _) fit b).symm
  have high : (pad (h+v) (List.ofFn b)).take h = List.ofFn (split fit b).1 := by
    rw [flat]
    simpa only [List.length_ofFn] using List.take_left (l₁ := List.ofFn (split fit b).1)
      (l₂ := List.ofFn (split fit b).2)
  have low : (pad (h+v) (List.ofFn b)).drop h = List.ofFn (split fit b).2 := by
    rw [flat]
    simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn (split fit b).1)
      (l₂ := List.ofFn (split fit b).2)
  have move : evalCircuitOutputs f.code (List.ofFn a) = List.ofFn b := evalCircuitOutputs_code f a
  have advance (tail : List Bool) : (data ++ false :: tail).drop (data.length+1) = tail := by
    rw [← List.drop_drop, List.drop_left]; rfl
  simp only [step, args, frame, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, Bool.false_eq_true, ite_false,
    advance, cut, rest, move, List.take_left, high, low, List.ofFn_injective.eq_iff,
    check_spec]
  cases hit : mark (split fit) (bank (R := 2^u) h v data) y b with
  | none => rfl
  | some r => simp [label, b]

def finish (a : Args) (xs : List Bool) :=
  xs.take a.1.2.2 ++ xs.drop (a.1.2.2 + 1 + a.2.1)

def finishCode (u : ℕ) : Registers.Routine argsEnc (size u)
    (fun a => a.1.2.2 + (u+a.1.2.1+2)) finish := by
  apply Classical.choice
  apply build (size_poly u) (by polytime)
  have raw := read_instance.comp (ComputableInPolyTime.snd _ _ |>.comp
    (ComputableInPolyTime.fst argsEnc encBits))
  have width := raw.fst'.fst'
  unfold finish
  polytime

private theorem finish_spec (a : BitString s) (done : Bool) (z : Label (2^u) v) :
    finish (args h v data.length f x y) (frame data done a z) = data ++ label z := by
  have skip : (List.ofFn a ++ label z).drop s = label z := by
    simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn a) (l₂ := label z)
  simp only [finish, args, frame, List.take_left, ← List.drop_drop, List.drop_left,
    List.drop_succ_cons, List.drop_zero, skip]

private theorem stopped (n : ℕ) (a : BitString s) (z : Label (2^u) v) (tail : List Bool)
    (row : Row) (ok : Frame row (frame data true a z ++ tail)) :
    let A := args h v data.length f x y
    Frame (run (repeatCode n ((stepCode u).code A) ++ (finishCode u).code A) row)
      ((data ++ label z) ++ tail) := by
  let A := args h v data.length f x y
  induction n generalizing row with
  | zero =>
    have output := (finishCode u).spec A _ _ _ (frame_size data f x y z true a)
      (by rw [finish_spec]; simp [A, args, label]) ok
    rw [finish_spec] at output
    exact output
  | succ n ih =>
    have fixed : step u A (frame data true a z) = frame data true a z := by
      simp [step, A, args, frame]
    have len := frame_size (h := h) data f x y z true a
    have next := (stepCode u).spec A _ _ _ len (by rw [fixed]; exact len) ok
    rw [fixed] at next
    dsimp only
    rw [repeat_succ, List.append_assoc, run_append]
    exact ih _ next

private theorem active (n : ℕ) (a : BitString s) (z : Label (2^u) v) (tail : List Bool)
    (row : Row) (ok : Frame row (frame data false a z ++ tail)) :
    let A := args h v data.length f x y
    let found := seek (split fit) (bank h v data) (f.eval Boolean.interpretation) y n a
    Frame (run (repeatCode n ((stepCode u).code A) ++ (finishCode u).code A) row)
      ((data ++ label (found.getD z)) ++ tail) := by
  let A := args h v data.length f x y
  induction n generalizing row a with
  | zero =>
    have output := (finishCode u).spec A _ _ _ (frame_size data f x y z false a)
      (by rw [finish_spec]; simp [A, args, label]) ok
    rw [finish_spec] at output
    exact output
  | succ n ih =>
    have eq := step_spec fit data f x y a z
    have next := (stepCode u).spec A _ _ _ (frame_size data f x y z false a)
      (by rw [eq]; exact frame_size data f x y _ _ _) ok
    rw [eq] at next
    dsimp only
    rw [repeat_succ, List.append_assoc, run_append, seek]
    cases hit : mark (split fit) (bank (R := 2^u) h v data) y (f.eval Boolean.interpretation a) with
    | none =>
      rw [hit] at next
      exact ih _ _ next
    | some r =>
      rw [hit] at next
      exact stopped data f x y n _ r tail _ next

def program (u n : ℕ) (a : Args) :=
  (initCode u).code a ++ (repeatCode n ((stepCode u).code a) ++ (finishCode u).code a)

/-- A raw jump is a single repeated short program, with one setup and
one projection. Arbitrary caller data can be kept after the seed and label. -/
theorem program_spec (n : ℕ) (z : Label (2^u) v) (tail : List Bool)
    (row : Row) (ok : Frame row ((data ++ label z) ++ tail)) :
    Frame (run (program u n (args h v data.length f x y)) row)
      ((data ++ label (jump (split fit) (bank h v data) (f.eval Boolean.interpretation)
        x y n z)) ++ tail) := by
  have start := (initCode u).spec (args h v data.length f x y) _ _ _
    (by simp [args, label]) (by rw [init_spec fit]; exact frame_size data f x y _ _ _) ok
  rw [init_spec fit] at start
  rw [program, run_append, jump]
  dsimp only
  by_cases done : decode (split fit) (bank h v data) x y z = y
  · simp only [done, decide_true, ite_true] at start ⊢
    exact stopped data f x y n y none tail _ start
  · simp only [done, decide_false, ite_false] at start ⊢
    exact active fit data f x y n _ z tail _ start

end
end CellularAutomata.Separation.Orbit.Raw
