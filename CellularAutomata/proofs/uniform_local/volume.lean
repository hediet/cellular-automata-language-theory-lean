import CellularAutomata.proofs.uniform_local.sensitivity
import CellularAutomata.proofs.uniform_local.correctness

/-!
# Shared dependency volume

Use the free ternary tree, with the actual input symbols as leaves. Equal
subtrees are shared even across different words. A simulator need only return
one bit, but a finite target can detect removal of any one of these subtrees.
Counting all such perturbations gives a bound for every finite batch, not
just the prefixes along a single input.
-/

namespace CellularAutomata.UniformLocal

variable {α β ι : Type}

inductive Term (α : Type) where
  | leaf (symbol : α)
  | node (left center right : Term α)
  deriving DecidableEq

namespace Term

def eval (C : CellAutomaton α β) : Term α → C.Q
  | .leaf a => C.embed a
  | .node l c r => C.δ (l.eval C) (c.eval C) (r.eval C)

def nodes [DecidableEq α] : Term α → Finset (Term α)
  | .leaf a => {.leaf a}
  | .node l c r => insert (.node l c r) (l.nodes ∪ c.nodes ∪ r.nodes)

@[simp] theorem mem_nodes [DecidableEq α] (t : Term α) : t ∈ t.nodes := by
  cases t <;> simp [nodes]

end Term

/-! ## One computation for a batch of endpoints -/

/-- The cell whose backward cone ends on the rightmost letter of `w`.
An empty prefix means that the entire cone is in the left exterior. -/
def tip : ℕ → Word α → Term (Option α)
  | 0, w => .leaf w.getLast?
  | t+1, w => .node (tip t w.dropLast.dropLast) (tip t w.dropLast) (tip t w)

def root (w : Word α) := tip (w.length - 1) w

private theorem last_take (w : Word α) (x : ℤ) (hx : x ≤ w.length) :
    (w.take x.toNat).getLast? = word_to_config w (x-1) := by
  by_cases h : 0 < x
  · rw [word_to_config_apply, dif_pos (by omega)]
    show (w.take x.toNat).getLast? = some _
    rw [List.getLast?_eq_getElem?, List.length_take, List.getElem?_take,
      if_pos (by omega), show min x.toNat w.length - 1 = (x-1).toNat by omega,
      List.getElem?_eq_getElem (by omega)]
  · show (w.take x.toNat).getLast? = _
    rw [word_to_config_apply, dif_neg (by omega), show x.toNat = 0 by omega]
    rfl

private theorem shorten (w : Word α) (x : ℤ) (hx : x ≤ w.length) :
    (w.take x.toNat).dropLast = w.take (x-1).toNat := by
  rw [List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1
  omega

theorem eval_tip (C : CellAutomaton (Option α) β) (w : Word α)
    (t : ℕ) (x : ℤ) (hx : x ≤ w.length) :
    (tip t (w.take x.toNat)).eval C = C.nextt w t (x-1-t) := by
  induction t generalizing x with
  | zero =>
    show C.embed (w.take x.toNat).getLast? = _
    rw [last_take w x hx, Nat.cast_zero, sub_zero]
    rfl
  | succ t ih =>
    show (tip (t+1) (w.take x.toNat)).eval C = _
    rw [tip, Term.eval, shorten w x hx, shorten w (x-1) (by omega),
      ih _ (by omega), ih _ (by omega), ih x hx, CellAutomaton.nextt_succ,
      CellAutomaton.next_apply]
    congr 2 <;> omega

theorem eval_root (C : CellAutomaton (Option α) β) (w : Word α) (hne : w ≠ []) :
    C.project ((root w).eval C) = C.trace w (w.length - 1) := by
  have hn := List.length_pos_of_ne_nil hne
  have eq := eval_tip C w (w.length - 1) w.length le_rfl
  rw [Int.toNat_natCast, List.take_length,
    show (w.length : ℤ) - 1 - ↑(w.length - 1) = 0 by omega] at eq
  exact congrArg C.project eq

variable [DecidableEq α]

/-- The empty word has no RT endpoint in the simulation contract. -/
def dag (batch : Finset (Word α)) : Finset (Term (Option α)) :=
  (batch.erase []).biUnion fun w => (root w).nodes

def volume (batch : Finset (Word α)) := (dag batch).card

theorem mem_dag {batch : Finset (Word α)} {u : Term (Option α)} :
    u ∈ dag batch ↔ ∃ w ∈ batch, w ≠ [] ∧ u ∈ (root w).nodes := by
  simp only [dag, Finset.mem_biUnion, Finset.mem_erase]
  simp only [and_assoc, and_left_comm]

/-! ## Charging each shared node only once -/

namespace Sensitivity

variable {C : CellAutomaton α β} {D : ι → CellAutomaton α β} {k : ℕ}
    (h : Sensitivity C D k)

omit [DecidableEq α] in
private def agreesAt : Term α → ι → Prop
  | .leaf a, i => h.rel i (C.embed a) ((D i).embed a)
  | .node l c r, i => ∀ x y z,
      h.rel i (l.eval C) x → h.rel i (c.eval C) y → h.rel i (r.eval C) z →
      h.rel i (C.δ (l.eval C) (c.eval C) (r.eval C)) ((D i).δ x y z)

omit [DecidableEq α] in
private theorem test (t : Term α) :
    ExceptAtMost (k+k) fun i => h.agreesAt t i ∧
      ∀ x, h.rel i (t.eval C) x → C.project (t.eval C) = (D i).project x := by
  apply ExceptAtMost.and _ (h.readout _)
  cases t with
  | leaf a => exact h.initial a
  | node l c r => exact h.step (l.eval C) (c.eval C) (r.eval C)

private theorem related (t : Term α) (i : ι) (ok : ∀ u ∈ t.nodes, h.agreesAt u i) :
    h.rel i (t.eval C) (t.eval (D i)) := by
  induction t with
  | leaf a => exact ok _ (Term.mem_nodes _)
  | node l c r il ic ir =>
    show h.rel i (C.δ _ _ _) ((D i).δ _ _ _)
    have step := ok _ (Term.mem_nodes _)
    simp only [Term.nodes, Finset.forall_mem_insert, Finset.forall_mem_union] at ok
    exact step _ _ _ (il ok.2.1.1) (ic ok.2.1.2) (ir ok.2.2)

theorem batch {C : CellAutomaton (Option α) β} {D : ι → CellAutomaton (Option α) β}
    (h : Sensitivity C D k) (words : Finset (Word α)) :
    ExceptAtMost (volume words * (k+k)) fun i => ∀ w ∈ words, w ≠ [] →
      C.trace w (w.length-1) = (D i).trace w (w.length-1) := by
  have tests := ExceptAtMost.collect (dag words) h.test
  rw [Finset.sum_const, smul_eq_mul] at tests
  apply tests.mono
  intro i good w hw hne
  have sub : (root w).nodes ⊆ dag words :=
    fun _ hu => mem_dag.mpr ⟨w, hw, hne, hu⟩
  rw [← eval_root _ w hne, ← eval_root _ w hne]
  exact (good _ (sub (Term.mem_nodes _))).2 _
    (h.related _ i fun u hu => (good u (sub hu)).1)

/-- Charge only the columns in `part`. A column contains all the heights
ending at one prefix. A cut has two incoming columns, since a child can
remove zero, one or two letters from that prefix. -/
theorem sweep {C : CellAutomaton (Option α) β} {D : ι → CellAutomaton (Option α) β}
    (h : Sensitivity C D k) (part : Finset (Word α)) (n : ℕ)
    (edge : Word α → Prop)
    (cover : ∀ w ∈ part, ∀ v : Word α, v <+: w → w.length ≤ v.length+2 →
      v ∈ part ∨ edge v) :
    ExceptAtMost (part.card*n*(k+k)) fun i =>
      (∀ v, edge v → ∀ s < n, h.rel i ((tip s v).eval C) ((tip s v).eval (D i))) →
      ∀ w ∈ part, ∀ t < n,
        h.rel i ((tip t w).eval C) ((tip t w).eval (D i)) ∧
        C.project ((tip t w).eval C) = (D i).project ((tip t w).eval (D i)) := by
  let items := part ×ˢ Finset.range n
  let terms := items.image (fun z => tip z.2 z.1)
  have tests := ExceptAtMost.collect terms h.test
  rw [Finset.sum_const,smul_eq_mul] at tests
  have size : terms.card ≤ part.card*n :=
    Finset.card_image_le.trans (by simp [items])
  apply (tests.weaken (Nat.mul_le_mul_right _ size)).mono
  intro i good boundary
  suffices rel : ∀ t < n, ∀ w ∈ part, h.rel i ((tip t w).eval C) ((tip t w).eval (D i)) by
    intro w hw t ht
    have hit : tip t w ∈ terms := Finset.mem_image.mpr
      ⟨(w,t),Finset.mem_product.mpr ⟨hw,Finset.mem_range.mpr ht⟩,rfl⟩
    exact ⟨rel t ht w hw,(good _ hit).2 _ (rel t ht w hw)⟩
  intro t
  induction t with
  | zero =>
    intro ht w hw
    exact (good (tip 0 w) (Finset.mem_image.mpr
      ⟨(w,0),Finset.mem_product.mpr ⟨hw,Finset.mem_range.mpr ht⟩,rfl⟩)).1
  | succ t ih =>
    intro ht w hw
    have prev (v : Word α) (sub : v <+: w) (len : w.length ≤ v.length+2) :
        h.rel i ((tip t v).eval C) ((tip t v).eval (D i)) :=
      (cover w hw v sub len).elim (ih (by omega) v) (fun e => boundary v e t (by omega))
    have hit : tip (t+1) w ∈ terms := Finset.mem_image.mpr
      ⟨(w,t+1),Finset.mem_product.mpr ⟨hw,Finset.mem_range.mpr ht⟩,rfl⟩
    have drop := List.dropLast_prefix w
    exact (good _ hit).1 _ _ _
      (prev _ ((List.dropLast_prefix _).trans drop) (by simp;omega))
      (prev _ drop (by simp;omega)) (ih (by omega) w hw)

end Sensitivity

/-! ## A finite adversarial target -/

namespace Probe

/-- Intern only subtrees in this finite experiment. A forbidden node, or a
missing child, sends the computation to the absorbing failure state. -/
def intern (pool : Finset (Term α)) (ban : Option (Term α)) (t : Term α) :
    Option ↥pool :=
  if ht : t ∈ pool then if ban = some t then none else some ⟨t, ht⟩ else none

def ca (pool : Finset (Term α)) (ban : Option (Term α)) :
    CellAutomaton α Bool where
  Q := Option ↥pool
  embed a := intern pool ban (.leaf a)
  δ l c r := do
    let left ← l
    let center ← c
    let right ← r
    intern pool ban (.node left.val center.val right.val)
  project := Option.isNone

private theorem change (pool : Finset (Term α)) (t : Term α) :
    ExceptAtMost 1 fun i => intern pool none t = intern pool (some i) t := by
  refine ⟨{t}, by simp, ?_⟩
  intro i hi
  simp only [Finset.mem_singleton] at hi
  simp [intern, hi]

private def sensitive (pool : Finset (Term α)) :
    Sensitivity (ca pool none) (fun i => ca pool (some i)) 1 where
  rel _ := Eq
  initial a := change pool (.leaf a)
  step l c r := by
    suffices stable : ExceptAtMost 1 fun i =>
        (ca pool none).δ l c r = (ca pool (some i)).δ l c r by
      exact stable.mono fun _ good _ _ _ hl hc hr => hl ▸ hc ▸ hr ▸ good
    cases l <;> cases c <;> cases r <;> try exact .all fun _ => rfl
    exact change pool _
  readout _ := .all fun _ _ eq => congrArg Option.isNone eq

private def clean (ban : Option (Term α)) (t : Term α) :=
  ∀ u ∈ t.nodes, ban ≠ some u

open scoped Classical in
private theorem eval (pool : Finset (Term α)) (ban : Option (Term α)) (t : Term α)
    (sub : t.nodes ⊆ pool) :
    t.eval (ca pool ban) =
      if clean ban t then some ⟨t, sub (Term.mem_nodes t)⟩ else none := by
  induction t with
  | leaf a =>
    show intern pool ban (.leaf a) = _
    simp [intern, sub (Term.mem_nodes _), clean, Term.nodes, ite_not]
  | node l c r il ic ir =>
    have mem := sub (Term.mem_nodes _)
    simp only [Term.nodes, Finset.insert_subset_iff, Finset.union_subset_iff] at sub
    have ok : clean ban (.node l c r) ↔
        ban ≠ some (.node l c r) ∧ ((clean ban l ∧ clean ban c) ∧ clean ban r) := by
      simp only [clean, Term.nodes, Finset.forall_mem_insert, Finset.forall_mem_union]
    rw [Term.eval, il sub.2.1.1, ic sub.2.1.2, ir sub.2.2]
    by_cases hl : clean ban l <;> by_cases hc : clean ban c <;> by_cases hr : clean ban r <;>
      simp [ca, ok, hl, hc, hr, intern, mem, ite_not]

theorem detects (pool : Finset (Term (Option α))) (w : Word α) (hne : w ≠ [])
    (sub : (root w).nodes ⊆ pool) (i : Term (Option α)) (hi : i ∈ (root w).nodes) :
    (ca pool none).trace w (w.length-1) ≠ (ca pool (some i)).trace w (w.length-1) := by
  have good : clean none (root w) := by simp [clean]
  have bad : ¬clean (some i) (root w) := fun h => h i hi rfl
  rw [← eval_root _ _ hne, ← eval_root _ _ hne,
    eval _ _ _ sub, eval _ _ _ sub, if_pos good, if_neg bad]
  exact Bool.false_ne_true

private theorem faithful (pool : Finset (Term α)) (s : Term α) :
    ∀ u, s.eval (ca pool none) = some u → u.val = s := by
  have stored (x : Term α) (u : ↥pool) (h : intern pool none x = some u) : u.val = x := by
    unfold intern at h
    split at h <;> simp at h
    exact congrArg Subtype.val h.symm
  induction s with
  | leaf a => exact stored _
  | node l m r hl hm hr =>
    intro u h
    rw [Term.eval] at h
    cases left : l.eval (ca pool none) <;> rw [left] at h <;> try contradiction
    cases mid : m.eval (ca pool none) <;> rw [mid] at h <;> try contradiction
    cases right : r.eval (ca pool none) <;> rw [right] at h <;> try contradiction
    rename_i a b c
    rw [stored (.node a.val b.val c.val) u h,hl _ left,hm _ mid,hr _ right]

/-- One finite target distinguishes `t` even from terms not known in advance. -/
theorem singleton (t : Term α) :
    ∃ D : CellAutomaton α Bool, ∀ s : Term α, D.project (s.eval D) = true ↔ s = t := by
  let pool := t.nodes
  let C := ca pool none
  let test := fun q : Option ↥pool => decide (q.map Subtype.val = some t)
  let D : CellAutomaton α Bool := { C with project := test }
  have same (u : Term α) : u.eval D = u.eval C := by
    induction u with
    | leaf => rfl
    | node _ _ _ hl hm hr => rw [Term.eval,hl,hm,hr];rfl
  refine ⟨D,fun s => ?_⟩
  rw [same]
  change test (s.eval (ca pool none)) = true ↔ s = t
  constructor
  · cases h : s.eval (ca pool none) with
    | none => simp [test]
    | some u => simp [test,faithful _ _ _ h]
  · rintro rfl
    rw [eval _ _ _ (by exact Finset.Subset.refl _)]
    simp [test,clean]

/-- Agreement against every finite Boolean target identifies a free term. -/
theorem identify {s t : Term α}
    (h : ∀ C : CellAutomaton α Bool, C.project (s.eval C) = C.project (t.eval C)) :
    s = t := by
  obtain ⟨C,test⟩ := singleton t
  exact (test s).mp ((h C).trans ((test t).mpr rfl))

end Probe

variable [DecidableEq β]

/-- No Boolean endpoint compiler can increase shared volume by more than a
constant factor. The same compiler must handle the intact finite target and
all its single-node perturbations. -/
theorem Program.volume_bound (p : Program (Option α) (Option β) Bool)
    {A : Advice α β} {domain : Word α → Prop}
    (correct : CellAutomaton.PreservesRtEndpointOn A domain p.compile)
    (words : Finset (Word α)) (valid : ∀ w ∈ words, domain w) :
    volume (words.image A) ≤ volume words * (p.cost 1 + p.cost 1) := by
  let pool := dag (words.image A)
  obtain ⟨bad, bound, good⟩ := (p.sensitivity (Probe.sensitive pool)).batch words
  refine le_trans (Finset.card_le_card (t := bad) ?_) bound
  intro i hi
  obtain ⟨v, hv, hne, hit⟩ := mem_dag.mp hi
  have sub : (root v).nodes ⊆ pool := fun _ hu => mem_dag.mpr ⟨v, hv, hne, hu⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  have nonempty : w ≠ [] := by
    apply List.ne_nil_of_length_pos
    simpa only [advice_len] using List.length_pos_of_ne_nil hne
  by_contra outside
  have eq := good i outside w hw nonempty
  rw [correct _ w (valid w hw) nonempty, correct _ w (valid w hw) nonempty] at eq
  apply Probe.detects pool (A w) hne sub i hit
  simpa only [advice_len] using eq

/-- Unlike a test on prefixes of a single word, this also charges work
shared between inputs with different continuations. -/
def BoundedDistortion (A : Advice α β) : Prop :=
  ∃ K : ℕ, ∀ words : Finset (Word α), volume (words.image A) ≤ volume words * K

theorem BoundedDistortion.of_program (p : Program (Option α) (Option β) Bool)
    {A : Advice α β} (correct : CellAutomaton.PreservesRtEndpointOn A (fun _ => True) p.compile) :
    BoundedDistortion A :=
  ⟨_, fun words => p.volume_bound correct words (fun _ _ => trivial)⟩

end CellularAutomata.UniformLocal

namespace CellularAutomata.Advice.IsUniformlyLocallySimulatable

open UniformLocal

variable {α β : Type} [Alphabet α] [Alphabet β] {A : Advice α β}

theorem lifted_distortion (h : A.IsUniformlyLocallySimulatable) {σ : Type}
    [Alphabet σ] (π : σ → α) : BoundedDistortion (A.lift π).retainInput := by
  obtain ⟨p, correct⟩ := h σ π Bool
  exact .of_program p correct

/-- The same obstruction applies when the consumer ignores the raw track. -/
theorem distortion (h : A.IsUniformlyLocallySimulatable) : BoundedDistortion A := by
  obtain ⟨p, correct⟩ := h α id Bool
  let drop := relabel Bool (Option.map (Prod.snd : α × β → β))
  apply BoundedDistortion.of_program (p.compose drop)
  intro target w _ hne
  change (p.compile (drop.compile target)).trace w _ = _
  rw [correct _ _ trivial hne]
  change (drop.compile target).comp ((A.lift id).retainInput w) _ 0 = _
  rw [relabel_word, retainInput_snd]
  simp only [lift, List.map_id]
  rfl

end CellularAutomata.Advice.IsUniformlyLocallySimulatable
