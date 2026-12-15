import CellularAutomata.proofs.conditional.orbitClock
import CslibFrontier.Tactic.PolyTime

/-! Polynomial-time landmark tests on flat bit lists. The number of
graphs is fixed by the evaluator; the diagonal and state widths vary. -/

namespace CellularAutomata.Separation.Orbit.Landmarks
open Cslib Turing.MultiTapeTM
noncomputable section

variable {α : Type} {enc : α ↪ List Bool} {h v u : ℕ}

@[fun_prop] private theorem parity_poly {xs : α → List Bool}
    (hx : ComputableInPolyTime xs enc encBits) :
    ComputableInPolyTime (fun a => (xs a).sum) enc encBool := by
  simp_rw [List.sum_eq_foldl]
  exact ComputableInPolyTime.foldl' (encA := encBool) hx (.const 0) (.of_finite _)
    (.const 1) (by intros; simp)

def affine (h v : ℕ) (diag bias low : List Bool) :=
  (List.range h).map fun i => bias.getD i false +
    ((List.range v).map fun j =>
      diag.getD (i + (v - 1 - j)) false * low.getD j false).sum

@[fun_prop] theorem affine_poly {rows cols : α → ℕ} {diag bias low : α → List Bool}
    (hr : ComputableInPolyTime rows enc encUnary) (hc : ComputableInPolyTime cols enc encUnary)
    (hd : ComputableInPolyTime diag enc encBits) (hb : ComputableInPolyTime bias enc encBits)
    (hl : ComputableInPolyTime low enc encBits) :
    ComputableInPolyTime (fun a => affine (rows a) (cols a) (diag a) (bias a) (low a))
      enc encBits := by
  unfold affine
  simp only [Bool.add_eq_xor, Bool.mul_eq_and]
  polytime

private theorem tabulate (n : ℕ) (f : ℕ → Bool) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  rfl

theorem affine_spec (seed : Seed h v) (low : BitString v) :
    affine h v (List.ofFn seed.1) (List.ofFn seed.2) (List.ofFn low) =
      List.ofFn (seed.2 + BitString.toeplitzMul seed.1 low) := by
  simp only [affine, tabulate, List.sum_ofFn]
  apply congrArg List.ofFn
  funext i
  rw [List.getD_ofFn]
  change _ = seed.2 i + ∑ j, Matrix.toeplitz seed.1 i j * low j
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.toeplitz_apply, List.getD_ofFn,
    List.getD_ofFn seed.1 (⟨i.val + (v - 1 - j.val), by omega⟩ : Fin (h+v-1))]

def seedWidth (h v : ℕ) := h+v-1+h

def bank {R : ℕ} (h v : ℕ) (data : List Bool) (i : Fin R) : Seed h v :=
  let part := data.drop (i.val * seedWidth h v)
  (BitString.ofList _ part, BitString.ofList _ (part.drop (h+v-1)))

def pad (n : ℕ) (xs : List Bool) := (xs ++ List.replicate n false).take n

def graph (h v : ℕ) (data low : List Bool) (i : Fin (2^u)) :=
  let part := data.drop (i.val * seedWidth h v)
  affine h v (pad (h+v-1) part) (pad h (part.drop (h+v-1))) low

theorem graph_spec (data : List Bool) (low : BitString v) (i : Fin (2^u)) :
    graph h v data (List.ofFn low) i =
      List.ofFn ((bank h v data i).2 + BitString.toeplitzMul (bank h v data i).1 low) := by
  rw [← affine_spec]
  simp only [bank, graph, pad, BitString.ofFn_ofList_eq_take]

@[fun_prop] theorem graph_poly {rows cols : α → ℕ} {data low : α → List Bool}
    (i : Fin (2^u)) (hr : ComputableInPolyTime rows enc encUnary)
    (hc : ComputableInPolyTime cols enc encUnary) (hd : ComputableInPolyTime data enc encBits)
    (hl : ComputableInPolyTime low enc encBits) :
    ComputableInPolyTime (fun a => graph (rows a) (cols a) (data a) (low a) i) enc encBits := by
  unfold graph pad seedWidth
  polytime

def name (i : Fin (2^u)) := List.ofFn ((BitString.equivFin u).symm i)

private def first {R : ℕ} (indices : List (Fin R)) (test : Fin R → Bool)
    (write : Fin R → List Bool) :=
  ((indices.find? test).map write).getD []

private theorem first_poly {R : ℕ} (indices : List (Fin R))
    {test : α → Fin R → Bool} {write : α → Fin R → List Bool}
    (ht : ∀ i, ComputableInPolyTime (fun a => test a i) enc encBool)
    (hw : ∀ i, ComputableInPolyTime (fun a => write a i) enc encBits) :
    ComputableInPolyTime (fun a => first indices (test a) (write a)) enc encBits := by
  induction indices with
  | nil => exact .const []
  | cons i rest ih =>
    refine ((ht i).ite' (hw i) ih).of_enc_eq ?_
    intro a
    cases eq : test a i <;> simp [first, eq]

private theorem first_hit {R : ℕ} {test : Fin R → Bool} (hit : ∃ i, test i = true)
    (write : Fin R → List Bool) :
    first (List.finRange R) test write = write (Fin.find (fun i => test i = true) hit) := by
  let i := Fin.find (fun i => test i = true) hit
  have eq : (List.finRange R).find? test = some i := by
    refine List.find?_eq_some_iff_getElem.mpr
      ⟨Fin.find_spec hit, i.val, by simp, by simp, ?_⟩
    intro j hj
    have bound : j < (List.finRange R).length := by simpa using hj.trans i.isLt
    have bad : ¬test (List.finRange R)[j] = true :=
      Fin.find_min hit (j := (List.finRange R)[j]) (by
        rw [List.getElem_finRange]
        exact hj)
    simpa only [Bool.not_eq_true', Bool.not_eq_true] using bad
  simp only [first, eq, Option.map_some, Option.getD_some, i]

/-- Empty means no hit. Acceptance is a nonempty all-zero label. -/
def check (u h v : ℕ) (data high low : List Bool) (target : Bool) :=
  if target then List.replicate (u+v+2) false
  else first (List.finRange (2^u))
    (fun i => decide (high = graph h v data low i))
    (fun i => true :: true :: (name i ++ low))

@[fun_prop] theorem check_poly (u : ℕ) {rows cols : α → ℕ} {data high low : α → List Bool}
    {target : α → Bool} (hr : ComputableInPolyTime rows enc encUnary)
    (hc : ComputableInPolyTime cols enc encUnary) (hd : ComputableInPolyTime data enc encBits)
    (ha : ComputableInPolyTime high enc encBits) (hl : ComputableInPolyTime low enc encBits)
    (ht : ComputableInPolyTime target enc encBool) :
    ComputableInPolyTime (fun a => check u (rows a) (cols a) (data a) (high a) (low a) (target a))
      enc encBits := by
  unfold check
  apply ht.ite' (by polytime)
  apply first_poly <;> intro i <;> polytime

theorem check_spec {X : Type} [DecidableEq X] (split : X ↪ BitString h × BitString v)
    (data : List Bool) (y z : X) :
    check u h v data (List.ofFn (split z).1) (List.ofFn (split z).2) (decide (z = y)) =
      ((mark split (bank h v data) y z).map (fun r => List.ofFn (encodeLabel u v r))).getD [] := by
  let seeds := bank (R := 2^u) h v data
  let test := fun i : Fin (2^u) =>
    decide (List.ofFn (split z).1 = graph h v data (List.ofFn (split z).2) i)
  have agrees (i : Fin (2^u)) : test i = true ↔ residual split (seeds i).1 z = (seeds i).2 := by
    simp only [test, graph_spec, decide_eq_true_eq, List.ofFn_injective.eq_iff,
      residual, sub_eq_iff_eq_add, seeds]
  by_cases done : z = y
  · subst z
    simp only [check, mark, decide_true, ite_true, Option.map_some, Option.getD_some]
    change _ = List.ofFn (Fin.cons false (fun _ : Fin (u+v+1) => false))
    rw [List.ofFn_succ, Fin.cons_zero]
    simp [List.replicate_succ, List.ofFn_const]
  · rw [check, mark, ite_eq_right (by simpa using done), ite_eq_right done]
    split
    · rename_i hit
      have found := (exists_congr agrees).mpr hit
      have eq : Fin.find (fun i => test i = true) found = Fin.find _ hit := by
        apply le_antisymm
        · exact le_of_not_gt fun lt => Fin.find_min found lt ((agrees _).mpr (Fin.find_spec hit))
        · exact le_of_not_gt fun lt => Fin.find_min hit lt ((agrees _).mp (Fin.find_spec found))
      rw [first_hit found, eq]
      change _ = List.ofFn (Fin.cons true (Fin.cons true
        (Fin.append ((BitString.equivFin u).symm (Fin.find _ hit)) (split z).2)))
      simp [List.ofFn_succ, List.ofFn_fin_append, name]
    · rename_i miss
      have none : (List.finRange (2^u)).find? test = Option.none :=
        List.find?_eq_none.mpr (fun i _ hi => miss ⟨i, (agrees i).mp hi⟩)
      rw [first, none]
      rfl

def label (z : Label (2^u) v) := List.ofFn (encodeLabel u v z)

theorem label_accept : label (u := u) (v := v) none = List.replicate (u+v+2) false := by
  change List.ofFn (Fin.cons false (fun _ : Fin (u+v+1) => false)) = _
  rw [List.ofFn_cons, List.ofFn_const]
  exact List.replicate_succ.symm

theorem label_start : label (u := u) (v := v) (some none) =
    true :: List.replicate (u+v+1) false := by
  change List.ofFn (Fin.cons true (Fin.cons false (fun _ : Fin (u+v) => false))) = _
  rw [List.ofFn_cons, List.ofFn_cons, List.ofFn_const, List.replicate_succ]

theorem label_point (i : Fin (2^u)) (low : BitString v) :
    label (some (some (i,low))) = true :: true :: (name i ++ List.ofFn low) := by
  change List.ofFn (Fin.cons true (Fin.cons true
    (Fin.append ((BitString.equivFin u).symm i) low))) = _
  rw [List.ofFn_cons, List.ofFn_cons, List.ofFn_fin_append]
  rfl

def rebuild (u h v : ℕ) (data start target z : List Bool) :=
  if z.getD 0 false then
    if z.getD 1 false then
      let low := z.drop (u+2)
      first (List.finRange (2^u)) (fun i => decide (name i = (z.drop 2).take u))
        (fun i => graph h v data low i ++ low)
    else start
  else target

@[fun_prop] theorem rebuild_poly (u : ℕ) {rows cols : α → ℕ} {data start target z : α → List Bool}
    (hr : ComputableInPolyTime rows enc encUnary) (hc : ComputableInPolyTime cols enc encUnary)
    (hd : ComputableInPolyTime data enc encBits) (hs : ComputableInPolyTime start enc encBits)
    (ht : ComputableInPolyTime target enc encBits) (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime
      (fun a => rebuild u (rows a) (cols a) (data a) (start a) (target a) (z a)) enc encBits := by
  unfold rebuild
  apply ComputableInPolyTime.ite' (by polytime) _ ht
  apply ComputableInPolyTime.ite' (by polytime) _ hs
  apply first_poly
  · intro i
    have equal : ComputableInPolyTime (fun q : List Bool × List Bool => decide (q.1 = q.2))
        (encProd encBits encBits) encBool := by polytime
    exact equal.comp ((ComputableInPolyTime.const (name i)).prod
      ((hz.bitsDropWithInput (.const 2)).bitsTakeWithInput (.const u)))
  · intro i; polytime

def flatten (p : BitString h × BitString v) := List.ofFn p.1 ++ List.ofFn p.2

theorem flatten_injective : Function.Injective (flatten (h := h) (v := v)) := by
  intro a b eq
  apply (Fin.appendEquiv h v).injective
  apply List.ofFn_injective
  change List.ofFn (Fin.append a.1 a.2) = List.ofFn (Fin.append b.1 b.2)
  rwa [List.ofFn_fin_append, List.ofFn_fin_append]

private theorem point (data start target : List Bool) (i : Fin (2^u)) (low : BitString v) :
    rebuild u h v data start target (label (some (some (i,low)))) =
      flatten ((bank h v data i).2 + BitString.toeplitzMul (bank h v data i).1 low, low) := by
  have len : (name i).length = u := List.length_ofFn
  have get : (name i ++ List.ofFn low).take u = name i := by
    simpa only [len] using List.take_left (l₁ := name i) (l₂ := List.ofFn low)
  have rest : (name i ++ List.ofFn low).drop u = List.ofFn low := by
    simpa only [len] using List.drop_left (l₁ := name i) (l₂ := List.ofFn low)
  have unique (j : Fin (2^u)) : name j = name i ↔ j = i := by
    simp only [name, List.ofFn_injective.eq_iff, Equiv.apply_eq_iff_eq]
  have found : (List.finRange (2^u)).find? (fun j => decide (name j = name i)) = some i := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨by simp, i.val, by simp, by simp, ?_⟩
    intro j hj
    simp [unique, Fin.ext_iff, hj.ne]
  simp only [rebuild, label_point, List.getD_cons_zero, List.getD_cons_succ, ite_true,
    List.drop_succ_cons, List.drop_zero, get, rest, first, found, Option.map_some,
    Option.getD_some, graph_spec, flatten]

theorem decode_spec {X : Type} (split : X ↪ BitString h × BitString v) (x₀ : X)
    (write : X → List Bool) (restore : List Bool → List Bool)
    (left : ∀ x, restore (flatten (split x)) = write x)
    (outside : ∀ p, (¬∃ x, split x = p) → restore (flatten p) = write x₀)
    (data : List Bool) (target : X) (z : Label (2^u) v) :
    restore (rebuild u h v data (flatten (split x₀)) (flatten (split target)) (label z)) =
      write (decode split (bank h v data) x₀ target z) := by
  rcases z with _ | (_ | ⟨i,low⟩)
  · rw [label_accept, decode]
    simpa [rebuild, List.replicate_succ] using left target
  · rw [label_start, decode]
    simpa [rebuild, List.replicate_succ] using left x₀
  · rw [point, decode]
    let seed := bank h v data i
    let pair := (seed.2 + BitString.toeplitzMul seed.1 low, low)
    let : Nonempty X := ⟨x₀⟩
    change restore (flatten pair) =
      write (if split (Function.invFun split pair) = pair then Function.invFun split pair else x₀)
    split
    · rename_i eq
      exact (congrArg (restore ∘ flatten) eq.symm).trans (left _)
    · rename_i miss
      exact outside pair (fun found => miss (Function.invFun_eq found))

end
end CellularAutomata.Separation.Orbit.Landmarks
