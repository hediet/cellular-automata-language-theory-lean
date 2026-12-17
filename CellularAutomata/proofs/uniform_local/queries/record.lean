import CellularAutomata.proofs.uniform_local.queries.expressions
import CellularAutomata.proofs.uniform_local.centered.words

/-!
# A projection-independent table recording the zero-answer execution

The first bank is the wrapper's own memory. The second holds the
requests made while constructing this cell, followed by those that
would be made if the output were read here. Only the first bank feeds
the next round.
-/

namespace CellularAutomata.UniformLocal.Queries

variable {σ α R S : Type} (r : LocalRule σ (Option α) Bool)

abbrev Reg := Fin r.registers

structure Page (R : Type) where
  tag : r.Control
  mem : Reg r → Open (Option α) R
  tests : List (Open (Option α) R)

def Page.all {r : LocalRule σ (Option α) Bool} (b : Page r R) :=
  b.tests ++ (value b.tag r.project).tests.map (Term.fill b.mem)

private def gather (d : Log (Option α) R r.Control)
    (f : Reg r → Log (Option α) R (Open (Option α) R)) : Page r R :=
  ⟨d.result,fun i => (f i).result,d.tests ++ (List.ofFn fun i => (f i).tests).flatten⟩

private def first (a : σ) : Page r Empty :=
  gather r ⟨r.initialControl a,[]⟩ fun i => state a (r.initialState i)

private def tick (d : Fin 3 → r.Control) : Page r (Fin 3 × Reg r) :=
  gather r (value d r.nextControl) fun i => state d (r.nextState i)

variable [Alphabet σ]

private def capacity :=
  (Finset.univ.sup fun a => (first r a).all.length) +
  (Finset.univ.sup fun d => (tick r d).all.length)

abbrev Index := Fin (capacity r + 1)
abbrev Slot := Reg r ⊕ Index r

private def packed (b : Page r R) (f : R → S) :
    r.Control × (Slot r → Open (Option α) S) :=
  let reindex := Term.fill (fun i => Term.leaf (.inr (f i)))
  (b.tag,Sum.elim (reindex ∘ b.mem) fun j =>
    reindex (b.all[j.val]?.getD (.leaf (.inl none))))

def table : Table σ (Option α) where
  Control := r.Control
  Slot := Slot r
  start a := packed r (first r a) Empty.elim
  step d := packed r (tick r d) (fun j => (j.1,.inl j.2))
  read _ := .leaf (.inl none)

variable (C : CellAutomaton (Option α) Bool)

private def original (s : (table r).Cell C.Q) : (r.compile C).Q :=
  (s.1,fun i => s.2 (.inl i))

private def Silent (s : (table r).Cell C.Q) :=
  ∀ j : Index r, C.project (s.2 (.inr j)) = false

private def evaluate (b : Page r R) (f : R → S) (v : S → C.Q) :=
  (table r).map (Term.plug C v) (packed r b f)

private theorem data (b : Page r R) (f : R → S) (v : S → C.Q) :
    original r C (evaluate r C b f v) =
      (b.tag,fun i => (b.mem i).plug C (v ∘ f)) := by
  refine Prod.ext rfl ?_
  funext i
  exact Term.plug_fill C v (fun j => .leaf (.inr (f j))) _

private theorem heard (b : Page r R) (f : R → S) (v : S → C.Q)
    (enough : b.all.length ≤ capacity r) (h : Silent r C (evaluate r C b f v)) :
    Quiet C (v ∘ f) b.tests ∧
      Quiet C (original r C (evaluate r C b f v)).2 (value b.tag r.project).tests := by
  have all : Quiet C (v ∘ f) b.all := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ht
    have eq := h ⟨j,by omega⟩
    change C.project (((b.all[j]?.getD (.leaf (.inl none))).fill
      (fun i => .leaf (.inr (f i)))).plug C v) = false at eq
    rw [List.getElem?_eq_getElem hj,Option.getD_some,Term.plug_fill] at eq
    exact eq
  rw [Page.all,quiet_append] at all
  rw [data]
  refine ⟨all.1,fun t ht => ?_⟩
  have eq := all.2 _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  rwa [Term.plug_fill] at eq

omit [Alphabet σ] in
private theorem split_tests (d : Log (Option α) R r.Control)
    (f : Reg r → Log (Option α) R (Open (Option α) R)) (v : R → C.Q)
    (h : Quiet C v (gather r d f).tests) :
    Quiet C v d.tests ∧ ∀ i, Quiet C v (f i).tests := by
  rw [gather,quiet_append] at h
  exact ⟨h.1,fun i t ht => h.2 t (List.mem_flatten.mpr
    ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ht⟩)⟩

private def Match (a : (r.compile C).Q) (s : (table r).Cell C.Q) :=
  a = original r C s ∧ (r.compile C).project a = (value s.1 r.project).result

private theorem initial (a : σ) (ok : Silent r C (((table r).compile C).embed a)) :
    Match r C ((r.compile C).embed a) (((table r).compile C).embed a) := by
  let f : Empty → Empty := Empty.elim
  let v : Empty → C.Q := Empty.elim
  have size : (first r a).all.length ≤ capacity r :=
    (Finset.le_sup (f := fun x => (first r x).all.length) (Finset.mem_univ a)).trans
      (Nat.le_add_right ..)
  have terms := heard r C (first r a) f v size ok
  have mem := (split_tests r C _ _ _ terms.1).2
  have eq : (r.compile C).embed a = original r C (evaluate r C (first r a) f v) := by
    rw [data,show v ∘ f = v from funext fun i => i.elim]
    refine Prod.ext rfl ?_
    funext i
    have ev := state_eq C (v ∘ f) a (r.initialState i) (mem i)
    rw [show v ∘ f = v from funext fun i => i.elim] at ev
    exact ev
  exact ⟨eq,by rw [eq]; exact value_eq C _ _ r.project terms.2⟩

open Flat (near)

private theorem advance (l m u : (table r).Cell C.Q)
    (ok : Silent r C (((table r).compile C).δ l m u)) :
    Match r C ((r.compile C).δ (original r C l) (original r C m) (original r C u))
      (((table r).compile C).δ l m u) := by
  let row := near l m u
  let d : Fin 3 → r.Control := fun i => (row i).1
  let f : Fin 3 × Reg r → Fin 3 × Slot r := fun j => (j.1,.inl j.2)
  let v : Fin 3 × Slot r → C.Q := fun j => (row j.1).2 j.2
  have size : (tick r d).all.length ≤ capacity r :=
    (Finset.le_sup (f := fun x => (tick r x).all.length) (Finset.mem_univ d)).trans
      (Nat.le_add_left ..)
  have terms := heard r C (tick r d) f v size ok
  have written := split_tests r C _ _ _ terms.1
  have eq : (r.compile C).δ (original r C l) (original r C m) (original r C u) =
      original r C (evaluate r C (tick r d) f v) := by
    rw [data]
    let update := fun x : Fin 3 → (r.compile C).Q =>
      let states := fun j : Fin 3 × Reg r => (x j.1).2 j.2
      let tags := fun i => (x i).1
      (r.nextControl.eval C states tags,fun i => (r.nextState i).eval C states tags)
    change update (near (original r C l) (original r C m) (original r C u)) = _
    rw [Table.near_map (original r C)]
    exact Prod.ext (value_eq C (v ∘ f) d _ written.1)
      (funext fun i => state_eq C (v ∘ f) d _ (written.2 i))
  exact ⟨eq,by rw [eq]; exact value_eq C _ _ r.project terms.2⟩

theorem fallback {δ : Type} [Alphabet δ] (r : LocalRule (Option δ) (Option α) Bool)
    (w : Word δ) (n : ℕ)
    (miss : ∀ t p, t + Int.natAbs p ≤ n →
      ∀ j : Index r, C.project ((((table r).compile C).nextt w t p).2 (.inr j)) = false) :
    (r.compile C).trace w n = (value (((table r).run w n 0).1) r.project).result := by
  have run (t : ℕ) (p : ℤ) (inside : t + p.natAbs ≤ n) :
      Match r C ((r.compile C).nextt w t p) (((table r).compile C).nextt w t p) := by
    induction t generalizing p with
    | zero => exact initial r C _ (miss _ _ inside)
    | succ t ih =>
      rw [CellAutomaton.nextt_succ,CellAutomaton.next_apply,(ih (p-1) (by omega)).1,
        (ih p (by omega)).1,(ih (p+1) (by omega)).1,CellAutomaton.nextt_succ,
        CellAutomaton.next_apply]
      exact advance r C _ _ _ (by
        simpa only [CellAutomaton.nextt_succ,CellAutomaton.next_apply,Silent] using miss _ _ inside)
  have h := (run n 0 (by simp)).2
  rw [← Table.interpret_run] at h
  exact h

end CellularAutomata.UniformLocal.Queries
