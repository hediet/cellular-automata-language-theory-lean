import CellularAutomata.proofs.conditional.orbitRoute
import CslibFrontier.Tactic.PolyTime

/-! A single left-to-right scan of the child trace. The short prefix is
`low address | valid | requested bit | remaining guesses | selected value`.
Only the last field changes during a table. Between tables check and
consume one high guess, then install the selected low address. -/

namespace CellularAutomata.Separation.Orbit.Power.Scan
open Cslib Turing.MultiTapeTM Registers
noncomputable section

variable {h l : ℕ}

abbrev Shape := ℕ × ℕ × ℕ
abbrev shapeEnc := encProd encUnary (encProd encUnary encUnary)
abbrev Key := ℕ × ℕ × List Bool
abbrev keyEnc := encProd encUnary (encProd encUnary encBits)

def size (h l g : ℕ) := l + (1 + ((h+l) + (g + (h+l))))

def setup (a : Shape) (xs : List Bool) :=
  let (h,l,g) := a
  let p := h+l
  let state := xs.drop g
  (state.drop h).take l ++ (true :: (state.drop p ++ (xs.take g ++ state.take p)))

def pick (a : Key) (xs : List Bool) :=
  let (p,g,key) := a
  let k := key.length + (1 + (p+g))
  if xs.take key.length = key then xs.take k ++ xs.drop (k+p)
  else xs.take (k+p)

def commit (a : Shape) (xs : List Bool) :=
  let (h,l,g) := a
  let p := h+l
  let suffix := xs.drop l
  let pending := (suffix.drop 1).drop p
  let saved := (pending.drop h).drop g
  let valid := suffix.getD 0 false && decide (saved.take h = pending.take h)
  saved.drop h ++ (valid :: ((suffix.drop 1).take p ++ ((pending.drop h).take g ++ saved)))

def finish (a : ℕ × ℕ) (xs : List Bool) :=
  let suffix := xs.drop a.1
  let index := count ((suffix.drop 1).take a.2)
  [suffix.getD 0 false && ((suffix.drop 1).drop a.2).getD index false]

def initCode : Registers.Routine shapeEnc (fun (h,l,g) => g + ((h+l) + (h+l)))
    (fun (h,l,g) => size h l g) setup :=
  Classical.choice (build (by polytime) (by unfold size; polytime) (by unfold setup; polytime))

def pickCode : Registers.Routine keyEnc (fun (p,g,key) => key.length + (1 + (p+g)) + p + p)
    (fun (p,g,key) => key.length + (1 + (p+g)) + p) pick :=
  Classical.choice (build (by polytime) (by polytime) (by unfold pick; polytime))

def commitCode : Registers.Routine shapeEnc (fun (h,l,g) => size h l (h+g))
    (fun (h,l,g) => size h l g) commit :=
  Classical.choice (build (by unfold size; polytime) (by unfold size; polytime)
    (by unfold commit; polytime))

def finishCode : Registers.Routine (encProd encUnary encUnary) (fun (l,p) => l + (1 + (p+p)))
    (fun _ => 1) finish :=
  Classical.choice (build (by polytime) (by polytime) (by unfold finish count; polytime))

def words (gs : List (BitString h)) := gs.flatMap List.ofFn

@[simp] theorem words_length (gs : List (BitString h)) : (words gs).length = gs.length*h := by
  simp [words, List.length_flatMap]

def buffer (low : BitString l) (valid : Bool) (j : Fin (h+l)) (gs : List (BitString h))
    (saved : State h l) :=
  List.ofFn low ++ (valid :: (unaryField (h+l) j.val ++ (words gs ++ List.ofFn (bits saved))))

@[simp] theorem buffer_length (low : BitString l) (valid : Bool) (j : Fin (h+l))
    (gs : List (BitString h)) (saved : State h l) :
    (buffer low valid j gs saved).length = size h l (gs.length*h) := by
  simp only [buffer, size, List.length_append, List.length_ofFn, List.length_cons,
    words_length, unary_length j.isLt.le]
  omega

private theorem split (u v : List Bool) {n : ℕ} (len : u.length = n) :
    (u ++ v).take n = u ∧ (u ++ v).drop n = v := len ▸ ⟨List.take_left, List.drop_left⟩

private theorem start_eq (x : State h l) (j : Fin (h+l)) (gs : List (BitString h)) :
    setup (h,l,gs.length*h) (words gs ++ (List.ofFn (bits x) ++ unaryField (h+l) j.val)) =
      buffer x.2 true j gs x := by
  simp only [setup, (split _ _ (words_length gs)).1, (split _ _ (words_length gs)).2,
    (split _ _ (List.length_ofFn (f := bits x))).1,
    (split _ _ (List.length_ofFn (f := bits x))).2, buffer]
  simp only [bits, List.ofFn_fin_append, List.append_assoc,
    (split _ _ (List.length_ofFn (f := x.1))).2, (split _ _ (List.length_ofFn (f := x.2))).1]

private theorem pick_eq (low key : BitString l) (valid : Bool) (j : Fin (h+l))
    (gs : List (BitString h)) (saved value : State h l) :
    pick (h+l,gs.length*h,List.ofFn key) (buffer low valid j gs saved ++ List.ofFn (bits value)) =
      buffer low valid j gs (if low = key then value else saved) := by
  let head := List.ofFn low ++ (valid :: (unaryField (h+l) j.val ++ words gs))
  have len : head.length = l + (1 + (h+l+gs.length*h)) := by
    simp only [head, List.length_append, List.length_ofFn, List.length_cons,
      unary_length j.isLt.le, words_length]
    omega
  have layout (z : State h l) : buffer low valid j gs z = head ++ List.ofFn (bits z) := by
    simp [buffer, head]
  have addr : ((head ++ List.ofFn (bits saved)) ++ List.ofFn (bits value)).take l =
      List.ofFn low := by
    simp only [head, List.append_assoc, (split _ _ (List.length_ofFn (f := low))).1]
  have whole : (head ++ List.ofFn (bits saved)).length = l + (1 + (h+l+gs.length*h)) + (h+l) := by
    rw [List.length_append, len, List.length_ofFn]
  rw [pick, layout, layout, List.length_ofFn]
  simp only [addr, List.ofFn_injective.eq_iff, (split _ _ whole).1, (split _ _ whole).2]
  simp only [List.append_assoc, (split _ _ len).1]
  split <;> rfl

private theorem commit_eq (low : BitString l) (valid : Bool) (j : Fin (h+l))
    (high : BitString h) (gs : List (BitString h)) (z : State h l) :
    commit (h,l,gs.length*h) (buffer low valid j (high :: gs) z) =
      buffer z.2 (valid && decide (z.1 = high)) j gs z := by
  have pending : words (high :: gs) = List.ofFn high ++ words gs := by simp [words]
  simp only [commit, buffer, (split _ _ (List.length_ofFn (f := low))).2,
    List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
    (split _ _ (unary_length j.isLt.le)).1, (split _ _ (unary_length j.isLt.le)).2,
    pending, List.append_assoc, (split _ _ (List.length_ofFn (f := high))).1,
    (split _ _ (List.length_ofFn (f := high))).2, (split _ _ (words_length gs)).1,
    (split _ _ (words_length gs)).2, bits, List.ofFn_fin_append,
    (split _ _ (List.length_ofFn (f := z.1))).1,
    (split _ _ (List.length_ofFn (f := z.1))).2, List.ofFn_injective.eq_iff]

private theorem finish_eq (low : BitString l) (valid : Bool) (j : Fin (h+l)) (z : State h l) :
    finish (l,h+l) (buffer low valid j [] z) = [valid && bits z j] := by
  simp only [finish, buffer, (split _ _ (List.length_ofFn (f := low))).2,
    List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, words, List.flatMap_nil,
    List.nil_append, (split _ _ (unary_length j.isLt.le)).1,
    (split _ _ (unary_length j.isLt.le)).2, count_unary]
  simp

def rows (p g : ℕ) (keys : List (BitString l)) : Code :=
  keys.flatMap fun key => pickCode.code (p,g,List.ofFn key)

private def records (f : State h l → State h l) (high : BitString h)
    (keys : List (BitString l)) :=
  keys.flatMap fun key => List.ofFn (bits (f (high,key)))

private theorem rows_spec (f : State h l → State h l) (x : State h l) (valid : Bool)
    (j : Fin (h+l)) (gs : List (BitString h)) (keys : List (BitString l))
    (saved : State h l) (tail : List Bool) (s : Row)
    (input : Frame s (buffer x.2 valid j gs saved ++ (records f x.1 keys ++ tail))) :
    Frame (run (rows (h+l) (gs.length*h) keys) s)
      (buffer x.2 valid j gs (if x.2 ∈ keys then f x else saved) ++ tail) := by
  induction keys generalizing saved s with
  | nil => simpa [rows, records] using input
  | cons key keys ih =>
    let value := f (x.1,key)
    let updated := if x.2 = key then value else saved
    let args := (h+l,gs.length*h,List.ofFn key)
    have head : Frame s ((buffer x.2 valid j gs saved ++ List.ofFn (bits value)) ++
        (records f x.1 keys ++ tail)) := by
      simpa only [records, List.flatMap_cons, List.append_assoc, value] using input
    have result := pickCode.spec args _ _ _ (by simp [args, size]; omega)
      (by rw [pick_eq]; simp [args, size]; omega) head
    rw [pick_eq] at result
    have next := ih updated _ result
    rw [rows, List.flatMap_cons, run_append]
    have same : (if x.2 ∈ keys then f x else updated) =
        if x.2 ∈ key :: keys then f x else saved := by
      by_cases hit : x.2 = key
      · simp [updated, value, ← hit]
      · simp [updated, hit]
    rw [same] at next
    exact next

def walk (h l : ℕ) : ℕ → Code
  | 0 => rows (h+l) 0 (lows l) ++ finishCode.code (l,h+l)
  | n+1 => rows (h+l) ((n+1)*h) (lows l) ++ commitCode.code (h,l,n*h) ++ walk h l n

private theorem walk_spec (f : State h l → State h l) (x : State h l) (valid : Bool)
    (j : Fin (h+l)) (gs : List (BitString h)) (saved : State h l) (s : Row)
    (input : Frame s (buffer x.2 valid j gs saved ++ stream f (x.1 :: gs))) :
    (run (walk h l gs.length) s 0).answer = true ↔ valid = true ∧
      ∃ y, follow (tables f (x.1 :: gs)) x = some y ∧ bits y j = true := by
  induction gs generalizing x valid saved s
  all_goals
    have read (z : State h l) (gs : List (BitString h)) (b : Bool) (initial : State h l)
        (row : Row) (ok : Frame row (buffer z.2 b j gs initial ++ stream f (z.1 :: gs))) :
        Frame (run (rows (h+l) (gs.length*h) (lows l)) row)
          (buffer z.2 b j gs (f z) ++ stream f gs) := by
      have covered : z.2 ∈ lows l :=
        List.mem_ofFn.mpr ⟨BitString.equivFin l z.2, Equiv.symm_apply_apply _ _⟩
      have out := rows_spec f z b j gs (lows l) initial (stream f gs) row (by
        simpa only [records, stream, table, List.flatMap_cons, List.flatMap_map] using ok)
      rwa [ite_eq_left covered] at out
    have result := read _ _ _ _ _ input
    have skip (z : State h l) (gs : List (BitString h)) :
        follow (tables f (z.1 :: gs)) z = follow (tables f gs) (f z) := by
      change follow ((z.1, table f z.1) :: tables f gs) z = _
      rw [follow, ite_eq_left rfl, read_table]
      rfl
    rw [skip]
  case nil =>
    rw [List.length_nil, Nat.zero_mul] at result
    have out := finishCode.spec (l,h+l) _ _ _ (by simp [size]) (by rw [finish_eq]; rfl) result
    rw [finish_eq] at out
    have answer := out.store 0 (by simp)
    simp only [Nat.cast_zero, zero_add, List.cons_append, List.getElem_cons_zero] at answer
    simp [walk, answer, tables, follow]
  case cons high gs ih =>
    rw [List.length_cons] at result
    have out := commitCode.spec (h,l,gs.length*h) _ _ _
      (by rw [buffer_length, List.length_cons, Nat.succ_mul, Nat.add_comm _ h])
      (by rw [commit_eq]; simp) result
    rw [commit_eq] at out
    rw [List.length_cons, walk, run_append, run_append]
    rw [ih (high,(f x).2) _ (f x) _ out]
    by_cases good : (f x).1 = high
    · subst high
      simp [tables, follow, read_table]
    · simp [tables, follow, good]

private theorem unpack_words (n h : ℕ) (w : List Bool) (len : w.length = n*h) :
    words (List.ofFn (unpack n h (BitString.ofList (n*h) w))) = w := by
  have eq (u : BitString (n*h)) : words (List.ofFn (unpack n h u)) = List.ofFn u := by
    rw [words, List.flatMap_def, List.map_ofFn, List.ofFn_mul u]
    congr 1
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    change u (finProdFinEquiv (i,j)) = _
    congr 1
    apply Fin.ext
    simp [Nat.mul_comm, Nat.add_comm]
  rw [eq, BitString.ofFn_ofList len]

def scan (n h l : ℕ) :=
  front ((n+1) * (2^l * (h+l)) + 1) (n*h + ((h+l) + (h+l))) ++
    initCode.code (h,l,n*h) ++ walk h l n

theorem scan_spec (n : ℕ) (f : State h l → State h l) (x : State h l)
    (j : Fin (h+l)) (params w : List Bool) (hw : w.length = n*h) (s : Row)
    (input : Prenex.Stores s 0 (stream f (List.ofFn (slots n x w)) ++
      false :: (w ++ request x j params))) (pin : ∀ p, (s p).origin = decide (p = 0)) :
    (run (scan n h l) s 0).answer = true ↔
      ∃ y, follow (tables f (List.ofFn (slots n x w))) x = some y ∧ bits y j = true := by
  let gs := List.ofFn (unpack n h (BitString.ofList (n*h) w))
  let trace := stream f (x.1 :: gs)
  let common := words gs ++ (List.ofFn (bits x) ++ unaryField (h+l) j.val)
  have count : gs.length = n := List.length_ofFn
  have packed : words gs = w := unpack_words n h w hw
  have names : List.ofFn (slots n x w) = x.1 :: gs := by
    simp only [slots, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, gs]
  rw [names] at input ⊢
  have len : trace.length = (n+1) * (2^l * (h+l)) := by
    have keys : (lows l).length = 2^l := List.length_ofFn
    simp [trace, stream, table, List.length_flatMap, Function.comp_def, keys, count,
      Nat.succ_mul, Nat.add_comm]
  have fields : common.length = n*h + ((h+l) + (h+l)) := by
    simp only [common, List.length_append, words_length, count, List.length_ofFn,
      unary_length j.isLt.le]
  have begin : Frame s ((trace ++ [false]) ++ common ++ params) := by
    refine ⟨pin, ?_⟩
    simpa only [common, packed, trace, request, List.append_assoc, List.cons_append,
      List.nil_append] using input
  have restored := front_spec _ _ _ begin
  rw [List.length_append, len, List.length_singleton, fields] at restored
  have ready : Frame (run (front ((n+1) * (2^l * (h+l)) + 1) common.length) s)
      (common ++ trace) := by
    rw [fields]
    refine ⟨restored.pin, ?_⟩
    intro i hi
    have data := restored.store
    rw [← List.append_assoc] at data
    exact (data i (by rw [List.length_append]; exact hi.trans_le (Nat.le_add_right ..))).trans
      (List.getElem_append_left hi)
  rw [fields] at ready
  have init := initCode.spec (h,l,gs.length*h) common trace _ (by rw [count]; exact fields)
    (by unfold common; rw [start_eq, buffer_length]) ready
  unfold common at init
  rw [start_eq] at init
  have result := walk_spec f x true j gs x _ init
  simp only [count, true_and] at result
  rw [scan, run_append, run_append]
  exact result

end
end CellularAutomata.Separation.Orbit.Power.Scan

namespace CellularAutomata.Separation.Orbit.Power
open Turing.MultiTapeTM
noncomputable section

def router := Classical.choose exists_router

theorem router_poly : ComputableInPolyTime router layoutEnc (wordEnc Op) :=
  (Classical.choose_spec exists_router).1

def layer (C : CA_rt Token) (n h l r : ℕ) (child : Code) :=
  compile C n ((h+l) + ((h+l) + r)) (h := h) (l := l) queryLabel
    (router (n*h,h,l,r)) child (Scan.scan n h l)

/-- The route and scan are actual array programs. The only semantic
hypothesis about the child is its behavior on well-formed bit requests. -/
theorem layer_spec (C : CA_rt Token) (ordered : Query.Ordered C) (search : Search C)
    (n : ℕ) {h l : ℕ} (f : State h l → State h l) (params : List Bool) (child : Code)
    (correct : ∀ x j, eval child (request x j params) = bits (f x) j)
    (x : State h l) (j : Fin (h+l)) :
    eval (layer C n h l params.length child) (request x j params) = bits (f^[n+1] x) j := by
  unfold layer
  rw [← request_length x j params]
  refine compile_spec C n ordered search f x (fun z => bits z j) _ _ _ _ _ ?_
    (Scan.scan_spec n f x j params)
  intro w hw i
  have route := (Classical.choose_spec exists_router).2 x j params w hw i
  rw [eval, run_append, router, route]
  exact correct _ _

theorem layers_spec (C : CA_rt Token) (ordered : Query.Ordered C) (search : Search C)
    (n depth : ℕ) {h l : ℕ} (f : State h l → State h l) (params : List Bool) (child : Code)
    (correct : ∀ x j, eval child (request x j params) = bits (f x) j)
    (x : State h l) (j : Fin (h+l)) :
    eval ((layer C n h l params.length)^[depth] child) (request x j params) =
      bits (f^[(n+1)^depth] x) j := by
  induction depth generalizing x j with
  | zero => simpa using correct x j
  | succ depth ih =>
    rw [Function.iterate_succ_apply', pow_succ, Function.iterate_mul]
    exact layer_spec C ordered search n _ params _ ih x j

end
end CellularAutomata.Separation.Orbit.Power
