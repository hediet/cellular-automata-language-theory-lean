import CellularAutomata.proofs.advice_theory.chunks.bounded_images

/-!
# Reading a fixed list of expansions

Under unique-witness projection, test any fixed number of consecutive
expansions of the same input. A checked pair track implements doubling;
the projection is injective even if the subsequent expansions erase.
-/

namespace CellularAutomata.MenuTests

open Separation.Blocks MenuLanguage

variable {X Y I : Type}

private def duplicate (w : Word X) : Word (X ⊕ X) := w.map Sum.inl ++ w.map Sum.inr

private theorem double_test [Alphabet X] (unique : RtBoundedImages 1)
    {P : Word (X ⊕ X) → Prop} (t : Test P) : Test fun w => P (duplicate w) := by
  let U := (X ⊕ X) × (X ⊕ X)
  choose pair len eq using fun w : Word X =>
    pair_up (duplicate w) w.length (by simp [duplicate];omega)
  let right := Sum.elim (fun _ : X => []) (fun x : X => [x])
  have read (f : X ⊕ X → Word X) : Test fun z : Word (X × U) =>
      (expand (z.map Prod.snd)).flatMap f = z.map Prod.fst := by
    simp only [expand,List.flatMap_assoc,List.map_eq_flatMap]
    exact Test.equal _ _
  have graph : Test fun z : Word (X × U) => expand (z.map Prod.snd) = duplicate (z.map Prod.fst) := by
    refine ((ordered.packed.pull Prod.snd).conj ((read leftLetters).conj (read right))).congr ?_
    intro z
    have rightEq (u v : Word X) : (u.map Sum.inl ++ v.map Sum.inr).flatMap right = v := by
      simp [right,List.flatMap_map]
    constructor
    · rintro ⟨⟨u,v,h⟩,a,b⟩
      rw [h,left_eq] at a
      rw [h,rightEq] at b
      rw [h,a,b];rfl
    intro e
    rw [e]
    exact ⟨⟨_,_,rfl⟩,left_eq ..,rightEq ..⟩
  let D := fun z : Word (X × U) => expand (z.map Prod.snd) = duplicate (z.map Prod.fst) ∧
    P (expand (z.map Prod.snd))
  have one : BoundedFibers Prod.fst {z | D z} 1 := by
    refine fun w => ⟨{w ⨂ pair w},by simp,?_⟩
    rintro z ⟨e,_⟩ rfl
    exact Finset.mem_singleton.mpr (List.zip_of_prod rfl
      (PairCoding.expand_injective (e.trans (eq _).symm)))
  have check : Test D := graph.conj (t.packed.pull Prod.snd)
  refine (Test.iff_rt.mpr (unique _ _ _ _ (Test.iff_rt.mp check) one)).congr ?_
  intro w
  constructor
  · rintro ⟨z,⟨e,h⟩,rfl⟩
    rwa [← e]
  intro ok
  refine ⟨w ⨂ pair w,?_,List.map_fst_zip (len w).ge⟩
  change D _
  unfold D
  rw [List.map_fst_zip (len w).ge,List.map_snd_zip (len w).le,eq]
  exact ⟨rfl,ok⟩

private theorem empty (v : Word X) : v.flatMap (fun _ => ([] : Word Y)) = [] := by simp

private theorem passes [Alphabet X] [Alphabet Y] (unique : RtBoundedImages 1)
    {P : Word Y → Prop} (t : Test P) (l : List I) (f : I → X → Word Y) :
    Test fun w : Word X => P (l.flatMap fun i => w.flatMap (f i)) := by
  suffices ∀ (V : Type) [Alphabet V] (head : V → Word Y) (read : V → Word X),
      Test fun w : Word V =>
        P (w.flatMap head ++ l.flatMap (fun i => (w.flatMap read).flatMap (f i))) by
    simpa [empty] using this X (fun _ => []) (fun x => [x])
  induction l with
  | nil =>
    intro V _ head _
    simpa using t.flatMap head
  | cons i l ih =>
    intro V _ head read
    let a := Sum.elim head (fun v => (read v).flatMap (f i))
    let b := Sum.elim (fun _ : V => []) read
    refine (double_test unique (ih _ a b)).congr fun w => ?_
    simp [a,b,duplicate,List.flatMap_map,List.flatMap_assoc,empty]

def Rows (g : Word X → Word Y) :=
  ∃ l : List (Option X → Word Y), ∀ w : Word X,
    l.flatMap (fun f => (w.map some ++ [none]).flatMap f) = g w

namespace Rows

variable {Z : Type} {g h : Word X → Word Y}

theorem basic (f : X → Word Y) (endWord : Word Y) :
    Rows fun w => w.flatMap f ++ endWord := by
  exact ⟨[fun a => a.elim endWord f],fun w => by simp [List.flatMap_map]⟩

theorem const (u : Word Y) : Rows fun _ : Word X => u := by
  simpa [empty] using basic (fun _ : X => []) u

theorem append (a : Rows g) (b : Rows h) : Rows fun w => g w ++ h w := by
  obtain ⟨l,hg⟩ := a
  obtain ⟨r,hh⟩ := b
  exact ⟨l ++ r,fun w => by rw [List.flatMap_append,hg,hh]⟩

theorem map (a : Rows g) (k : Y → Z) : Rows fun w => (g w).map k := by
  obtain ⟨l,hg⟩ := a
  exact ⟨l.map (fun f x => (f x).map k),fun w => by
    simp only [← hg,List.map_flatMap,List.flatMap_map]⟩

theorem many (l : List I) {f : I → Word X → Word Y} (a : ∀ i, Rows (f i)) :
    Rows fun w => l.flatMap (fun i => f i w) := by
  induction l with
  | nil => exact const []
  | cons i l ih => exact (a i).append ih

theorem test [Alphabet X] [Alphabet Y] (a : Rows g) (unique : RtBoundedImages 1)
    {P : Word Y → Prop} (t : Test P) : Test fun w => P (g w) := by
  obtain ⟨l,eq⟩ := a
  refine (((passes unique t l id).snoc none).pull some).congr fun w => ?_
  rw [← eq];rfl

end Rows
end CellularAutomata.MenuTests
