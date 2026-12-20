import CellularAutomata.proofs.advice_theory.chunks.indexed.words

/-!
# Searching indexed families of words

Families can have many more members than a single CA row can hold.
Quantification is by a fixed-depth formula over their generators, not
by serializing the family. Only the final bounded menus are enumerated.
-/

namespace CellularAutomata.Indexed

open MenuTests

set_option linter.concreteInstances false

variable {X Y α β I : Type}

def Check (P : Word X → Word α → Prop) :=
  ∀ {Y} [Alphabet Y] {v : Word Y → Word α} (π : Y → X), Row v →
    Test fun w => P (w.map π) (v w)

structure Search (S : Word X → Finset (Word α)) : Prop where
  query : ∀ {Y} [Alphabet Y] (π : Y → X) (P : Word Y → Word α → Prop), Check P →
    Test fun w => ∃ x ∈ S (w.map π), P w x

variable {S T : Word X → Finset (Word α)} {v : Word X → Word α}
  {P : Word X → Word α → Prop} {n : Word X → ℕ}

theorem Check.lift (t : Check P) (π : Y → X) : Check fun w => P (w.map π) :=
  fun σ h => (t (π ∘ σ) h).congr fun _ => by simp [List.map_map]

namespace Search

theorem congr (h : Search S) (e : ∀ w, S w = T w) : Search T := funext e ▸ h

theorem lift (h : Search S) (π : Y → X) : Search fun w => S (w.map π) :=
  ⟨fun σ P t => (h.query (π ∘ σ) P t).congr fun _ => by simp [List.map_map]⟩

theorem empty : Search (fun _ : Word X => (∅ : Finset (Word α))) :=
  ⟨fun _ _ _ => (Test.fixed False).congr fun _ => by simp⟩

variable [Alphabet X]

theorem ex (h : Search S) (t : Check P) : Test fun w => ∃ x ∈ S w, P w x :=
  (h.query id P t).congr fun _ => by simp

theorem all (h : Search S) (t : Check P) : Test fun w => ∀ x ∈ S w, P w x :=
  (h.ex (P := fun w x => ¬P w x) fun π v => (t π v).neg).neg.congr fun _ => by simp

theorem single (h : Row v) : Search fun w => {v w} :=
  ⟨fun π _ t => (t id (h.lift π)).congr fun _ => by simp⟩

omit [Alphabet X] in
theorem filter (h : Search S) [∀ w, DecidablePred (P w)] (t : Check P) :
    Search fun w => (S w).filter (P w) := by
  constructor
  intro Y _ π B b
  have test := h.query π (fun w x => P (w.map π) x ∧ B w x) fun σ v =>
    (t.lift π σ v).conj (b σ v)
  exact test.congr fun _ => by simp [and_assoc]

omit [Alphabet X] in
theorem bind [DecidableEq β] (h : Search S) {F : Word X → Word α → Finset (Word β)}
    (k : ∀ {Y} [Alphabet Y] {v : Word Y → Word α} (π : Y → X), Row v →
      Search fun w => F (w.map π) (v w)) :
    Search fun w => (S w).biUnion (F w) := by
  constructor
  intro Y _ π B b
  refine (h.query π (fun w x => ∃ y ∈ F (w.map π) x, B w y) ?_).congr fun w => ?_
  · intro Z _ v σ hv
    exact ((k (π ∘ σ) hv).ex (P := fun w => B (w.map σ))
      fun τ y => b.lift σ τ y).congr fun _ => by simp [List.map_map]
  simp only [Finset.mem_biUnion]
  grind

omit [Alphabet X] in
theorem image [DecidableEq β] (h : Search S) {f : Word X → Word α → Word β}
    (k : ∀ {Y} [Alphabet Y] {v : Word Y → Word α} (π : Y → X), Row v →
      Row fun w => f (w.map π) (v w)) :
    Search fun w => (S w).image (f w) := by
  refine (h.bind (F := fun w x => {f w x}) fun π v => single (k π v)).congr fun w => ?_
  ext; simp [eq_comm]

omit [Alphabet X] in
theorem union [DecidableEq α] (h : Search S) (g : Search T) :
    Search fun w => S w ∪ T w :=
  ⟨fun π P t => ((h.query π P t).disj (g.query π P t)).congr fun _ => by
    simp only [Finset.mem_union];grind⟩

theorem insert [DecidableEq α] (h : Search S) (g : Row v) :
    Search fun w => Insert.insert (v w) (S w) :=
  ((single g).union h).congr fun _ => by simp

omit [Alphabet X] in
theorem finite [DecidableEq α] (s : Finset I) (F : Word X → I → Finset (Word α))
    (k : ∀ i, Search fun w => F w i) : Search fun w => s.biUnion (F w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty (α := α) (X := X))
  | insert a s _ ih => simpa only [Finset.biUnion_insert] using (k a).union ih

theorem range [Collapsed] [DecidableEq α] (h : Qty n)
    (F : Word X → ℕ → Finset (Word α))
    (k : ∀ {Y} [Alphabet Y] {i : Word Y → ℕ} (π : Y → X), Qty i →
      Search fun w => F (w.map π) (i w)) :
    Search fun w => (Finset.range (n w)).biUnion (F w) := by
  constructor
  intro Y _ π B b
  refine ((h.lift π).ex (P := fun w i => ∃ y ∈ F (w.map π) i, B w y) ?_).congr fun _ => ?_
  · intro Z _ i σ hi
    exact ((k (π ∘ σ) hi).ex (P := fun w => B (w.map σ))
      fun τ y => b.lift σ τ y).congr fun _ => by simp [List.map_map]
  simp only [Finset.mem_biUnion,Finset.mem_range]
  grind

variable [Alphabet α]

theorem erase (h : Search S) (g : Row v) : Search fun w => (S w).erase (v w) :=
  (h.filter (P := fun w x => x ≠ v w) fun π x => (x.eq (g.lift π)).neg).congr
    fun _ => Finset.filter_ne' ..

theorem mem (h : Search S) (g : Row v) : Test fun w => v w ∈ S w :=
  (h.ex (P := fun w x => x = v w) fun π x => x.eq (g.lift π)).congr fun _ => by simp

/-- A constant threshold needs only that many distinct witnesses. -/
theorem more (h : Search S) (k : ℕ) : Test fun w => k < (S w).card := by
  induction k generalizing X with
  | zero =>
    exact (h.ex (P := fun _ _ => True) fun _ _ => Test.fixed True).congr
      fun _ => by simp [Finset.card_pos,Finset.Nonempty]
  | succ k ih =>
    refine (h.ex (P := fun w x => k < ((S w).erase x).card) fun π x =>
      ih ((h.lift π).erase x)).congr fun w => ?_
    constructor
    · rintro ⟨a,ha,lt⟩
      rw [← Finset.card_erase_add_one ha]
      exact Nat.succ_lt_succ lt
    intro lt
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (S w).card by omega)
    exact ⟨a,ha,by rw [Finset.card_erase_of_mem ha];omega⟩

variable [Collapsed] [LinearOrder α]

def first (s : Finset (Word α)) := if h : s.Nonempty then s.min' h else []

omit [Alphabet X] [Alphabet α] [Collapsed] in
theorem first_mem (w : Word X) (ne : (S w).Nonempty) : first (S w) ∈ S w := by
  rw [first,dite_eq_left ne]
  exact Finset.min'_mem _ ne

theorem least (h : Search S) (bound : Qty n) (le : ∀ w, ∀ x ∈ S w, x.length ≤ n w) :
    Row fun w => first (S w) := by
  refine Row.build bound (fun w => ?_) ?_
  · unfold first
    split
    · exact le _ _ (Finset.min'_mem ..)
    exact Nat.zero_le _
  intro Y _ i π pos
  refine Letter.option fun a => ?_
  have s := h.lift π
  have check := s.ex (P := fun w x =>
    x[i w]? = some a ∧ ∀ y ∈ S (w.map π), ¬y < x) fun σ x =>
      (x.get (pos.lift σ) (some a)).conj
        ((s.lift σ).all fun τ y => (y.lt (x.lift τ)).neg)
  refine check.congr fun w => ?_
  by_cases ne : (S (w.map π)).Nonempty
  · rw [first,dite_eq_left ne]
    constructor
    · rintro ⟨x,hx,hit,lo⟩
      rw [le_antisymm (Finset.min'_le _ _ hx)
        (not_lt.mp (lo _ (Finset.min'_mem _ ne)))]
      exact hit
    intro hit
    exact ⟨_,Finset.min'_mem _ ne,hit,fun _ hy => not_lt.mpr (Finset.min'_le _ _ hy)⟩
  simp [first,Finset.not_nonempty_iff_eq_empty.mp ne]

theorem enumerate (h : Search S) (bound : Qty n) (le : ∀ w, ∀ x ∈ S w, x.length ≤ n w)
    (k : ℕ) (size : ∀ w, (S w).card ≤ k) :
    ∃ f : Fin k → Word X → Word α, (∀ i, Row (f i)) ∧
      (∀ w, ∀ x ∈ S w, ∃ i, f i w = x) ∧ ∀ w i, f i w ∈ S w ∨ f i w = [] := by
  induction k generalizing S with
  | zero =>
    refine ⟨Fin.elim0,fun i => i.elim0,fun w x hx => ?_,fun _ i => i.elim0⟩
    exact ((Finset.card_pos.mpr ⟨x,hx⟩).not_ge (size w)).elim
  | succ k ih =>
    let a := fun w => first (S w)
    have top := h.least bound le
    obtain ⟨f,rows,hit,mem⟩ := ih (h.erase top)
      (fun w x hx => le w x (Finset.mem_erase.mp hx).2) (fun w => by
        by_cases ne : (S w).Nonempty
        · rw [Finset.card_erase_of_mem (first_mem w ne)]
          have := size w
          omega
        simp [Finset.not_nonempty_iff_eq_empty.mp ne])
    refine ⟨Fin.cases a f,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · exact top
      · exact rows _
    · intro w x hx
      by_cases e : x = a w
      · exact ⟨0,e.symm⟩
      obtain ⟨i,hi⟩ := hit w x (Finset.mem_erase.mpr ⟨e,hx⟩)
      exact ⟨i.succ,hi⟩
    intro w i
    cases i using Fin.cases with
    | zero =>
      by_cases ne : (S w).Nonempty
      · exact .inl (first_mem w ne)
      exact .inr (by simp [a,first,ne])
    | succ j => exact (mem w j).imp_left (fun hx => (Finset.mem_erase.mp hx).2)

end Search
end CellularAutomata.Indexed
