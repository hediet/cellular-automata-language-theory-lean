import CellularAutomata.proofs.conditional.orbitInvoke
import CellularAutomata.proofs.conditional.orbitRaw

/-! Fine powers run the stopped walk on fine labels. A single tag
distinguishes a live fine label from an absorbing coarse label. -/

namespace CellularAutomata.Separation.Orbit
open Cslib Turing.MultiTapeTM Landmarks Registers
noncomputable section

theorem take_head {xs : List Bool} {n : ℕ} (len : xs.length = n) (tail : List Bool) :
    (xs ++ tail).take n = xs := len ▸ List.take_left

theorem drop_head {xs : List Bool} {n : ℕ} (len : xs.length = n) (tail : List Bool) :
    (xs ++ tail).drop n = tail := len ▸ List.drop_left

theorem label_length {u v : ℕ} (z : Label (2^u) v) : (label z).length = u+v+2 :=
  List.length_ofFn

theorem label_inj {u v : ℕ} : Function.Injective (label (u := u) (v := v)) :=
  List.ofFn_injective.comp (encodeLabel u v).injective

theorem label_flat {u v a b : ℕ} (eq : u+v+2 = a+b) (z : Label (2^u) v) :
    flatten (fields (encodeLabel u v) eq.le z) = label z := by
  rw [Raw.flatten_fields, ← eq, pad]
  exact take_head (label_length z) _

def labelSplit {u v a b : ℕ} (eq : u+v+2 = a+b) := fields (encodeLabel u v) eq.le

namespace Fine
variable {u v b h l a : ℕ}

abbrev Mode (u v b : ℕ) := Label (2^u) v ⊕ Label (2^u) b

def write : Mode u v b → List Bool
  | .inl z => false :: label z
  | .inr r => true :: pad (u+v+2) (label r)

theorem write_length (z : Mode u v b) : (write z).length = u+v+3 := by
  cases z <;> simp [write, label_length, pad]

def encode (h l : ℕ) (z : Mode u v b) := Power.pack h l (write z)

theorem encode_spec (fit : u+v+3 = h+l) (z : Mode u v b) :
    List.ofFn (Power.bits (encode h l z)) = write z :=
  Power.pack_spec ((write_length z).trans fit)

abbrev Shape := ℕ × ℕ × ℕ × ℕ
abbrev shapeEnc := encProd encUnary (encProd encUnary (encProd encUnary encUnary))

-- a,b are the high and low landmark widths, g the total seed width,
-- and cut the position of the second seed family.
def before (a : ℕ × ℕ) (xs : List Bool) :=
  let p := a.1 + 1
  let z := xs.take p
  let rest := xs.drop p
  let active := if z.getD 0 false then true :: List.replicate (a.1-1) false else z.drop 1
  (rest.drop p ++ active) ++ (z ++ rest.take p)

def next (u a b : ℕ) (seeds new old : List Bool) :=
  if old.getD 0 false then old else
  let hit := check u a b seeds (new.take a) (new.drop a)
    (decide (new = List.replicate (a+b) false))
  if hit = [] then false :: new else true :: pad (a+b) hit

def after (u : ℕ) (shape : Shape) (xs : List Bool) :=
  let (a,b,g,cut) := shape
  let n := a+b
  let seeds := (xs.take g).drop cut
  let rest := xs.drop g
  let old := rest.drop n
  let result := next u a b seeds (rest.take n) (old.take (n+1))
  [result.getD (Power.count (old.drop (n+1))) false]

def beforeCode : Registers.Routine (encProd encUnary encUnary)
    (fun (n,g) => (n+1) + ((n+1) + g)) (fun (n,g) => (g+n) + ((n+1)+(n+1))) before :=
  Classical.choice (build (by polytime) (by polytime) (by unfold before; polytime))

def afterCode (u : ℕ) : Registers.Routine shapeEnc
    (fun (a,b,g,_) => (g+(a+b)) + ((a+b+1)+(a+b+1))) (fun _ => 1) (after u) := by
  apply Classical.choice
  apply build (by polytime) (by polytime)
  unfold after next pad
  have counter := @Power.count_poly
  polytime

def source : Mode u v b → Label (2^u) v
  | .inl z => z
  | .inr _ => some none

private theorem before_eq (z : Mode u v b) (selector data : List Bool)
    (len : selector.length = u+v+3) :
    before (u+v+2,data.length) (write z ++ (selector ++ data)) =
      (data ++ label (source z)) ++ (write z ++ selector) := by
  simp only [before, take_head (write_length z), drop_head (write_length z), take_head len,
    drop_head len]
  cases z <;> simp [write, source, label_start]

variable (eq : u+v+2 = a+b) (data : List Bool) (cut : ℕ)
  (f : Label (2^u) v → Label (2^u) v)

def transition : Mode u v b → Mode u v b :=
  tick (labelSplit eq) (bank a b (data.drop cut)) f none

private theorem next_eq (z : Mode u v b) :
    next u a b (data.drop cut) (label (f (source z))) (write z) =
      write (transition eq data cut f z) := by
  cases z with
  | inr r => rfl
  | inl x =>
    let split := labelSplit eq
    have parts : label (f x) = List.ofFn (split (f x)).1 ++ List.ofFn (split (f x)).2 :=
      (label_flat eq (f x)).symm
    have high : (label (f x)).take a = List.ofFn (split (f x)).1 := by
      rw [parts]; exact take_head List.length_ofFn _
    have low : (label (f x)).drop a = List.ofFn (split (f x)).2 := by
      rw [parts]; exact drop_head List.length_ofFn _
    have target : List.replicate (a+b) false = label (u := u) (v := v) none :=
      eq ▸ label_accept.symm
    simp only [next, source, write, List.getD_cons_zero, Bool.false_eq_true, ite_false,
      high, low, target, label_inj.eq_iff, check_spec, transition, tick]
    cases hit : mark split (bank (R := 2^u) a b (data.drop cut)) none (f x) with
    | none => rfl
    | some r => simp [label, eq]

def program (u a b g cut : ℕ) (child : Code) :=
  openInput :: ((beforeCode.code (a+b,g) ++ child) ++ (afterCode u).code (a,b,g,cut))

theorem program_spec (fit : u+v+3 = h+l) (child : Code)
    (correct : ∀ z tail row, Frame row ((data ++ label z) ++ tail) →
      Frame (run child row) ((data ++ label (f z)) ++ tail)) (z : Mode u v b) (j : Fin (h+l)) :
    eval (program u a b data.length cut child) (Power.request (encode h l z) j data) =
      Power.bits (encode h l (transition eq data cut f z)) j := by
  let selector := Power.unaryField (h+l) j.val
  have len : selector.length = u+v+3 := (Power.unary_length j.isLt.le).trans fit.symm
  let xs := write z ++ (selector ++ data)
  have layout := before_eq z selector data len
  have prep := beforeCode.spec (u+v+2,data.length) xs [] _
    (by simp [xs, write_length, len]) (by rw [layout]; simp [write_length, len, label_length]; omega)
    (by rw [List.append_nil]; exact open_spec xs)
  rw [layout, List.append_nil] at prep
  have raw := correct _ _ _ prep
  let result := (data ++ label (f (source z))) ++ (write z ++ selector)
  have endStep : after u (a,b,data.length,cut) result =
      [Power.bits (encode h l (transition eq data cut f z)) j] := by
    have span : (write z).length = a+b+1 := by rw [write_length]; omega
    have width := (label_length (f (source z))).trans eq
    simp only [after, result, List.append_assoc, List.take_left, List.drop_left, take_head width,
      drop_head width, take_head span, drop_head span, next_eq eq data cut f, selector,
      Power.count_unary]
    rw [← encode_spec fit, List.getD_ofFn]
  have output := (afterCode u).spec (a,b,data.length,cut) result [] _
    (by simp only [result, List.length_append, label_length, write_length, len]; omega)
    (by rw [endStep]; rfl) (by rw [List.append_nil]; exact raw)
  rw [endStep] at output
  have answer := output.store 0 (by simp)
  rw [eval, program, Power.request, encode_spec fit, run_cons, run_append, run_append, ← eq]
  exact answer

end Fine
end
end CellularAutomata.Separation.Orbit
