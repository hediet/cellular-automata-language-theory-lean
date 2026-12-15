import CellularAutomata.proofs.conditional.orbitFine

/-! A coarse jump calls the powered fine walk once for its whole
result. The saved request supplies the timeout label and output index. -/

namespace CellularAutomata.Separation.Orbit.Coarse
open Cslib Turing.MultiTapeTM Landmarks Registers
noncomputable section

variable {u v a b h l : ℕ}

def restore (n : ℕ) (xs : List Bool) :=
  if xs = List.replicate n false then xs
  else if xs.getD 0 false && xs.getD 1 false then xs
  else true :: List.replicate (n-1) false

private theorem valid (z : Label (2^u) v) : restore (u+v+2) (label z) = label z := by
  rcases z with _ | (_ | ⟨i,low⟩)
  · simp [restore, label_accept]
  · simp [restore, label_start, List.replicate_succ]
  · simp [restore, label_point]

private theorem point_of_length (xs : List Bool) (len : xs.length = u+v) :
    ∃ z : Label (2^u) v, label z = true :: true :: xs := by
  let idBits := BitString.ofList u (xs.take u)
  let low := BitString.ofList v (xs.drop u)
  refine ⟨some (some (BitString.equivFin u idBits,low)), ?_⟩
  rw [label_point, name, Equiv.symm_apply_apply, BitString.ofFn_ofList (by simp [len]),
    BitString.ofFn_ofList (by simp [len]), List.take_append_drop]

private theorem outside (xs : List Bool) (len : xs.length = u+v+2)
    (miss : ¬∃ z : Label (2^u) v, label z = xs) :
    restore (u+v+2) xs = label (u := u) (v := v) (some none) := by
  have ne : xs ≠ List.replicate (u+v+2) false :=
    fun eq => miss ⟨none, label_accept.trans eq.symm⟩
  have bad : ¬(xs.getD 0 false && xs.getD 1 false) = true := by
    rcases xs with _ | ⟨p, _ | ⟨q,xs⟩⟩
    · simp at len
    · simp at len
    · simp only [List.length_cons, Nat.succ.injEq] at len
      cases p <;> cases q <;> simp
      exact miss (point_of_length xs len)
  rw [restore, ite_eq_right ne, ite_eq_right bad, label_start]
  rfl

variable (eq : u+v+2 = a+b) (data : List Bool) (cut : ℕ)

def initial (z : Label (2^u) b) :=
  decode (labelSplit eq) (bank a b (data.drop cut)) (some none) none z

private theorem initial_spec (z : Label (2^u) b) :
    restore (a+b) (rebuild u a b (data.drop cut)
      (true :: List.replicate (a+b-1) false) (List.replicate (a+b) false) (label z)) =
      label (initial eq data cut z) := by
  have flat (x : Label (2^u) v) : flatten (labelSplit eq x) = label x := label_flat eq x
  have left (x : Label (2^u) v) : restore (a+b) (flatten (labelSplit eq x)) = label x := by
    rw [flat, ← eq, valid]
  have fallback (p : BitString a × BitString b) (miss : ¬∃ x, labelSplit eq x = p) :
      restore (a+b) (flatten p) = label (u := u) (v := v) (some none) := by
    rw [← eq]
    apply outside _ (by simp [flatten, eq])
    rintro ⟨x,hx⟩
    exact miss ⟨x, flatten_injective ((flat x).trans hx)⟩
  have result := decode_spec (labelSplit eq) (some none) label _ left fallback (data.drop cut) none z
  rw [flat, flat, label_start, label_accept, eq, show u+v+1 = a+b-1 by omega] at result
  exact result

def encode (z : Label (2^u) b) := Power.pack 0 (u+b+2) (label z)

theorem encode_spec (z : Label (2^u) b) : List.ofFn (Power.bits (encode z)) = label z :=
  Power.pack_spec (by rw [label_length, zero_add])

def before (u : ℕ) (shape : Fine.Shape) (xs : List Bool) :=
  let (a,b,_,cut) := shape
  let p := u+b+2
  let z := xs.take p
  let data := xs.drop (p+p)
  let start := true :: List.replicate (a+b-1) false
  let target := List.replicate (a+b) false
  let init := restore (a+b) (rebuild u a b (data.drop cut) start target z)
  (false :: init) ++ data ++ xs.take (p+p)

def project (p : ℕ) (start result fallback : List Bool) :=
  if start.getD 1 false then
    if result.getD 0 false then (result.drop 1).take p else fallback
  else List.replicate p false

@[fun_prop] private theorem project_poly {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ} {start result fallback : α → List Bool}
    (hp : ComputableInPolyTime p enc encUnary) (hs : ComputableInPolyTime start enc encBits)
    (hr : ComputableInPolyTime result enc encBits) (hf : ComputableInPolyTime fallback enc encBits) :
    ComputableInPolyTime (fun x => project (p x) (start x) (result x) (fallback x))
      enc encBits := by
  unfold project
  polytime

def after (u : ℕ) (shape : Fine.Shape) (xs : List Bool) :=
  let (a,b,g,_) := shape
  let n := a+b+1
  let p := u+b+2
  let rest := xs.drop (n+1)
  let extra := rest.drop (n+g)
  let out := project p (rest.take n) (xs.take n) (extra.take p)
  [out.getD (Power.count (extra.drop p)) false]

def size (u : ℕ) (shape : Fine.Shape) :=
  let (a,b,g,_) := shape
  (a+b+1+g) + ((u+b+2) + (u+b+2))

def beforeCode (u : ℕ) : Registers.Routine Fine.shapeEnc
    (fun (_,b,g,_) => (u+b+2)+((u+b+2)+g)) (size u) (before u) := by
  apply Classical.choice
  apply build (by polytime) (by unfold size; polytime)
  unfold before restore
  polytime

def afterCode (u : ℕ) : Registers.Routine Fine.shapeEnc
    (fun shape => (shape.1+shape.2.1+1) + (size u shape + 1)) (fun _ => 1) (after u) := by
  apply Classical.choice
  apply build (by unfold size; polytime) (by polytime)
  unfold after
  have counter := @Power.count_poly
  polytime

private theorem before_eq (z : Label (2^u) b) (selector : List Bool)
    (width : selector.length = u+b+2) :
    before u (a,b,data.length,cut) (label z ++ (selector ++ data)) =
      Fine.write (b := b) (.inl (initial eq data cut z)) ++ data ++ (label z ++ selector) := by
  have len : (label z ++ selector).length = (u+b+2)+(u+b+2) := by
    rw [List.length_append, label_length, width]
  simp only [before, take_head (label_length z)]
  rw [← List.append_assoc, take_head len, drop_head len, initial_spec eq]
  rfl

variable (f : Label (2^u) v → Label (2^u) v) (n : ℕ)

def result (z : Label (2^u) b) : Fine.Mode u v b :=
  (Fine.transition eq data cut f)^[n] (.inl (initial eq data cut z))

def transition := jump (labelSplit eq) (bank (R := 2^u) a b (data.drop cut)) f (some none) none n

private theorem project_eq (room : b ≤ v) (z : Label (2^u) b) :
    project (u+b+2) (Fine.write (b := b) (.inl (initial eq data cut z)))
        (Fine.write (result eq data cut f n z)) (label z) =
      label (transition eq data cut f n z) := by
  have tag (x : Label (2^u) v) : (label x).getD 0 false = true ↔ x ≠ none := by
    rcases x with _ | (_ | ⟨i,low⟩) <;> simp [label_accept, label_start, label_point,
      List.replicate_succ]
  rw [transition, jump]
  dsimp only
  rw [seek_power]
  change _ = label (if initial eq data cut z = none then none else
    (result eq data cut f n z).getRight?.getD z)
  simp only [project, Fine.write, List.getD_cons_succ, tag]
  by_cases done : initial eq data cut z = none
  · simp only [done, ne_eq, not_true_eq_false, ite_false, ite_true, label_accept]
  · rw [ite_eq_left done, ite_eq_right done]
    cases result eq data cut f n z with
    | inl x => rfl
    | inr r =>
      have le : u+b+2 ≤ u+v+2 := by omega
      simp only [List.getD_cons_zero, ite_true, List.drop_succ_cons, List.drop_zero,
        pad, List.take_take, min_eq_left le, take_head (label_length r)]
      rfl

def program (C : CA_rt Token) (u a b g cut : ℕ) (child : Code) :=
  let shape := (a,b,g,cut)
  let p := u+b+2
  openInput :: (((beforeCode u).code shape ++ Power.invoke C (a+b+1) g (p+p) child) ++
    (afterCode u).code shape)

theorem program_spec (C : CA_rt Token) (ordered : Query.Ordered C)
    (fit : u+v+3 = h+l) (room : b ≤ v) (child : Code)
    (correct : ∀ x j, eval child (Power.request (Fine.encode h l x) j data) =
      Power.bits (Fine.encode h l ((Fine.transition eq data cut f)^[n] x)) j)
    (z : Label (2^u) b) (j : Fin (0+(u+b+2))) :
    eval (program C u a b data.length cut child) (Power.request (encode z) j data) =
      Power.bits (encode (transition eq data cut f n z)) j := by
  let selector := Power.unaryField (0+(u+b+2)) j.val
  let extra := label z ++ selector
  let xs := label z ++ (selector ++ data)
  let start : Fine.Mode u v b := .inl (initial eq data cut z)
  let out := result eq data cut f n z
  let shape := (a,b,data.length,cut)
  have len : selector.length = u+b+2 := (Power.unary_length j.isLt.le).trans (zero_add _)
  have width : extra.length = (u+b+2)+(u+b+2) := by simp [extra, label_length, len]
  have span : h+l = a+b+1 := by omega
  have layout := before_eq eq data cut z selector len
  have prep := (beforeCode u).spec shape xs [] _ (by simp [xs, shape, label_length, len])
    (by rw [layout]; simp only [shape, size, List.length_append, Fine.write_length, len,
      label_length]; omega) (by rw [List.append_nil]; exact open_spec xs)
  rw [layout, List.append_nil] at prep
  have call := Power.invoke_spec C ordered child data extra (Fine.encode h l start)
    (Fine.encode h l out) _ (correct start) (by rw [Fine.encode_spec fit]; exact prep)
  rw [Fine.encode_spec fit, Fine.encode_spec fit, span, width] at call
  let stream := Fine.write out ++ false :: (Fine.write start ++ data ++ extra)
  have answer : after u shape stream = [Power.bits (encode (transition eq data cut f n z)) j] := by
    have a₁ : (Fine.write out).length = a+b+1 := (Fine.write_length _).trans (by omega)
    have a₂ : (Fine.write start).length = a+b+1 := (Fine.write_length _).trans (by omega)
    have a₃ : (Fine.write start ++ data).length = a+b+1+data.length := by
      rw [List.length_append, a₂]
    have skip (tail : List Bool) :
        (Fine.write out ++ false :: tail).drop (a+b+1+1) = tail := by
      rw [← List.drop_drop, drop_head a₁]; rfl
    simp only [after, stream, shape, skip, take_head a₁, drop_head a₃]
    rw [List.append_assoc, take_head a₂]
    simp only [extra, take_head (label_length z), drop_head (label_length z),
      selector, Power.count_unary]
    rw [project_eq eq data cut f n room z, ← encode_spec, List.getD_ofFn]
  have done := (afterCode u).spec shape stream [] _
    (by simp only [shape, size, stream, List.length_append, List.length_cons, Fine.write_length,
      width]; omega) (by rw [answer]; rfl) (by rw [List.append_nil]; exact call)
  rw [answer] at done
  rw [eval, program, Power.request, encode_spec, run_cons, run_append, run_append]
  exact done.store 0 (by simp)

end
end CellularAutomata.Separation.Orbit.Coarse
