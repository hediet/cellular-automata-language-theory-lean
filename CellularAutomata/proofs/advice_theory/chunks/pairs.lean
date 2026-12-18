import CellularAutomata.proofs.advice_theory.chunks.images

/-!
# One test on two marked positions

On each prefix the test partitions the positions into a bounded number
of classes. Equal positions must receive equal pieces on every extension.
Neither names for the classes nor a rule for assigning pieces is given.
Each complete word needs just one factorization respecting all its cuts.
-/

namespace CellularAutomata

open Advice.MenuLinks MenuTests

namespace PairMenu

variable {α X I : Type}

abbrev Marked (α : Type) := α × Bool × Bool

/-- Marks are one-based. Zero means no mark on that track. -/
def mark (p : Word α) (i j : ℕ) : Word (Marked α) :=
  p ⨂ (marker_list p.length i ⨂ marker_list p.length j)

def value (v : Word X) : ℕ → Option X
  | 0 => none
  | i+1 => v[i]?

def Classes (L : Language (Marked α)) (color : Word α → ℕ → I) :=
  ∀ p, ∀ i ≤ p.length, ∀ j ≤ p.length, mark p i j ∈ L ↔ color p i = color p j

def Respects (L : Language (Marked α)) (w : Word α) (v : Word X) :=
  ∀ p, p <+: w → ∀ i ≤ p.length, ∀ j ≤ p.length,
    mark p i j ∈ L → value v i = value v j

private def record (q : Option X × Option X) (x : Marked α × X) :=
  (if x.1.2.1 then some x.2 else q.1, if x.1.2.2 then some x.2 else q.2)

private def agrees (v : Word (Marked α × X)) :=
  let q := v.foldl record (none,none)
  q.1 = q.2

def comparisons (B : I → Advice α X) : Language (Marked α) :=
  {u | ∀ k, agrees (u ⨂ B k (u.map Prod.fst))}

private theorem snoc (v : Word X) (x : X) (i : ℕ) :
    value (v ++ [x]) i = if v.length+1 == i then some x else value v i := by
  cases i with
  | zero => simp [value]
  | succ i =>
    by_cases lt : i < v.length
    · simp [value,List.getElem?_append_left lt,show v.length ≠ i by omega]
    by_cases eq : v.length = i
    · subst i; simp [value]
    simp [value,eq,List.getElem?_eq_none (show (v ++ [x]).length ≤ i by simp;omega),
      List.getElem?_eq_none (show v.length ≤ i by omega)]

private theorem recorded (p : Word α) (v : Word X) (i j : ℕ) (len : p.length = v.length) :
    (mark p i j ⨂ v).foldl record (none,none) = (value v i,value v j) := by
  induction p using List.reverseRecOn generalizing v with
  | nil =>
    have e : v = [] := by simpa using len.symm
    subst v
    cases i <;> cases j <;> rfl
  | append_singleton p a ih =>
    cases v using List.reverseRecOn with
    | nil => simp at len
    | append_singleton v x =>
      have size : p.length = v.length := by simpa using len
      have step : mark (p ++ [a]) i j = mark p i j ++ [(a,p.length+1 == i,p.length+1 == j)] := by
        simp only [mark,marker_list,List.length_append,List.length_singleton,List.range_succ,
          List.map_append,List.map_singleton]
        rw [List.zip_append (by simp),List.zip_append (by simp)]
        rfl
      rw [step,List.zip_append (by simp [mark,marker_list_len,size]),List.foldl_append,
        ih _ size,snoc,snoc,size]
      rfl

theorem comparison_classes (B : I → Advice α X) :
    Classes (comparisons B) (fun p i k => value (B k p) i) := by
  intro p i _ j _
  have raw : (mark p i j).map Prod.fst = p := List.map_fst_zip (by simp [marker_list_len])
  change (∀ k, agrees (_ ⨂ B k _)) ↔ _
  simp only [agrees,raw,recorded p _ i j (advice_len _ _).symm,funext_iff]

theorem comparison_respects (B : I → Advice α X)
    (prev : ∀ p a i, ∃ j, B j p = (B i (p ++ [a])).take p.length)
    (w : Word α) (k : I) : Respects (comparisons B) w (B k w) := by
  rintro p ⟨s,rfl⟩ i hi j hj yes
  have cover : ∃ l, B l p = (B k (p ++ s)).take p.length := by
    induction s using List.reverseRecOn generalizing k with
    | nil => exact ⟨k,by simp⟩
    | append_singleton s a ih =>
      obtain ⟨l,eq⟩ := prev (p ++ s) a k
      obtain ⟨m,h⟩ := ih l
      exact ⟨m,by simpa [eq,List.take_take] using h⟩
  obtain ⟨l,h⟩ := cover
  have same := congrFun ((comparison_classes B p i hi j hj).mp yes) l
  have get (n) (hn : n ≤ p.length) : value (B l p) n = value (B k (p ++ s)) n := by
    rw [h]
    cases n with
    | zero => rfl
    | succ n => simp [value,show n < p.length by omega]
  exact (get i hi).symm.trans (same.trans (get j hj))

theorem comparisons_rt [Alphabet α] [Alphabet X] [Fintype I] (B : I → Advice α X)
    (closed : ∀ k, Nonempty (B k).rt_closed) : comparisons B ∈ ℒ (CA_rt (Marked α)) := by
  apply Test.iff_rt.mp
  apply Test.all
  intro k
  have t : Test (@agrees α X) := Test.fold record (none,none) (fun q => q.1 = q.2)
  obtain ⟨C,ok⟩ := t
  let elim := (closed k).some (Marked α) Prod.fst
  refine ⟨elim.map C,fun u => ?_⟩
  rw [elim.spec]
  exact ok _

end PairMenu

namespace Advice

open PairMenu

attribute [local instance] pieceAlphabet

variable {α β : Type} {A : Advice α β} {c : ℕ} {tests : Set (Language (Marked α))}

def HasPairMenuAt (A : Advice α β) (tests : Set (Language (Marked α))) (c : ℕ) : Prop :=
  ∃ L ∈ tests, (∃ (I : Type) (_ : Fintype I) (color : Word α → ℕ → I), Classes L color) ∧
    ∀ w, ∃ v : Word (Piece β c), v.length = w.length ∧
      v.flatMap Subtype.val = A w ∧ Respects L w v

def HasPairMenu (A : Advice α β) (tests : Set (Language (Marked α))) : Prop :=
  ∃ c, A.HasPairMenuAt tests c

variable [Alphabet β]

private theorem pairs_of_family {I : Type} [Fintype I] (B : I → Advice α (Piece β c))
    (prev : ∀ p a i, ∃ j, B j p = (B i (p ++ [a])).take p.length)
    (hit : ∀ w, ∃ i, (B i w).flatMap Subtype.val = A w) (test : comparisons B ∈ tests) :
    A.HasPairMenuAt tests c := by
  classical
  refine ⟨_,test,⟨_,inferInstance,_,comparison_classes B⟩,fun w => ?_⟩
  obtain ⟨i,eq⟩ := hit w
  exact ⟨_,advice_len (B i) w,eq,comparison_respects B prev w i⟩

theorem HasPairMenuAt.prefixMenu (h : A.HasPairMenuAt tests c) :
    ∃ K, A.HasPrefixMenu K c := by
  classical
  obtain ⟨L,_,⟨I,fin,color,classes⟩,hit⟩ := h
  refine ⟨Fintype.card (I → Piece β c),fun p => ?_⟩
  let row := fun f : I → Piece β c => (List.range p.length).map fun i => f (color p (i+1))
  refine ⟨Finset.univ.image (fun f => (row f).flatMap Subtype.val),
    Finset.card_image_le.trans_eq Finset.card_univ,fun s => ?_⟩
  obtain ⟨v,len,eq,respect⟩ := hit (p ++ s)
  have assign (x : I) : ∃ y, ∀ i, i < p.length → color p (i+1) = x → v[i]? = some y := by
    by_cases used : ∃ i, i < p.length ∧ color p (i+1) = x
    · obtain ⟨j,hj,rfl⟩ := used
      refine ⟨v[j]'(by rw [len,List.length_append];omega),fun i hi same => ?_⟩
      rw [← List.getElem?_eq_getElem]
      exact respect p (List.prefix_append ..) _ hi _ hj ((classes p _ hi _ hj).mpr same)
    exact ⟨default,fun i hi e => (used ⟨i,hi,e⟩).elim⟩
  choose f spec using assign
  have same : row f = v.take p.length := by
    rw [List.length_append] at len
    apply List.ext_getElem (by simp [row,len])
    intro i hi _
    have lt : i < p.length := by simpa [row] using hi
    rw [List.getElem_take]
    simpa [row,List.getElem?_eq_getElem (show i < v.length by omega)] using
      (spec _ i lt rfl).symm
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ f),?_⟩
  rw [same]
  exact Chunks.prefix_of_pieces (fun x => x.property) len eq

theorem prefixMenu_iff_pairMenuAt :
    (∃ K, A.HasPrefixMenu K c) ↔ A.HasPairMenuAt Set.univ c := by
  refine ⟨?_,HasPairMenuAt.prefixMenu⟩
  rintro ⟨K,h⟩
  obtain ⟨B,prev,hit⟩ := h.pieces
  exact pairs_of_family B prev hit trivial

theorem prefixMenu_iff_pairMenu :
    (∃ K c, A.HasPrefixMenu K c) ↔ A.HasPairMenu Set.univ := by
  rw [exists_comm]
  exact exists_congr fun _ => prefixMenu_iff_pairMenuAt

theorem IsChunkedAt.pairMenu [Alphabet α] (h : A.IsChunkedAt c) :
    A.HasPairMenuAt (ℒ (CA_rt (Marked α))) c := by
  obtain ⟨I,fin,B,prev,hit,cl⟩ := h.pieces
  exact pairs_of_family B prev hit (comparisons_rt B cl)

end Advice
end CellularAutomata
