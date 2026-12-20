import CellularAutomata.proofs.advice_theory.chunks.indexed.digits
import CellularAutomata.proofs.advice_theory.chunks.indexed.pages

/-!
# Computing a single stem label for all continuations

There may be quadratically many early expressions, with duplicates.
Count *offsets*, not expressions: each possible offset of a given
colour is bounded by the length of that colour. Its membership test
searches the counter prefixes, physical times and two sides of a frame.
-/

namespace CellularAutomata.Indexed.Voting

open UniformLocal Pace Visibility MenuTests

set_option linter.concreteInstances false
set_option synthInstance.maxSize 2048

variable {X α β : Type} [Alphabet X] [Alphabet α] [Alphabet β] [Collapsed]
    (T : Machine α β) {v : Word X → Word (Input α)} {p : Word X → Word α}
    {b : Word X → Word Bool} {r j : Word X → ℕ}

private def matchesAt (b : Word Bool) (j : ℕ) (z : Term (Option (Output α β))) :=
  Ballot.colour z = b ∧ z.payload.length-1-z.height = j

private theorem page (w : Row v) (frame : Qty r) (colour : Row b) (offset : Qty j) :
    Test fun x => ∃ z ∈ Frame.page T (v x) (r x), matchesAt (b x) (j x) z := by
  let atTime := fun x t (side : Bool) =>
    let i := (r x : ℤ) - (t : ℕ)
    ∃ z ∈ Frame.work T (v x) t (if side then i else -1-i), matchesAt (b x) (j x) z
  refine (frame.ex_le (P := fun x t => ∃ side, atTime x t side) ?_).congr fun x => ?_
  · intro Y _ t π time
    refine Test.any fun side => ?_
    have i := (frame.lift π).coord.sub time.coord
    have loc : Coord (fun y => if side then ↑(r (y.map π)) - (t y : ℤ)
        else -1-(↑(r (y.map π))-(t y : ℤ))) := by
      cases side
      · exact (Coord.const (-1)).sub i
      exact i
    refine Records.work T (w.lift π) time loc
      (P := fun y => matchesAt (b (y.map π)) (j (y.map π))) fun f => ?_
    exact (((f.payload.map Prod.fst).map Prod.snd).eq (colour.lift π)).conj
      (((f.payload.length.sub (Qty.const 1)).sub f.height).eq (offset.lift π))
  simp only [atTime,Frame.mem_page]
  exact ⟨fun ⟨t,lt,d,z,hz,h⟩ => ⟨z,⟨t,lt,d,hz⟩,h⟩,
    fun ⟨z,⟨t,lt,d,hz⟩,h⟩ => ⟨t,lt,d,z,hz,h⟩⟩

theorem cut (w : Row p) : Qty fun x => Ballot.cut T (p x) :=
  w.length.sub (Qty.const (Ballot.reserve T))

private theorem offset (w : Row p) (colour : Row b) (index : Qty j) :
    Test fun x => j x ∈ Ballot.offsets T (p x) (b x) := by
  have bank := w.part (cut T w)
  refine (bank.ex (P := fun x u => ∃ z ∈ Frame.page T u (u.length-1),
    matchesAt (b x) (j x) z) fun π u =>
      page T u (u.length.sub (Qty.const 1)) (colour.lift π) (index.lift π)).congr fun x => ?_
  simp only [Ballot.offsets,Frame.early,Finset.mem_image,Finset.mem_filter,
    Finset.mem_biUnion,matchesAt]
  grind

theorem offsets (w : Row p) (colour : Row b) :
    Qty fun x => (Ballot.offsets T (p x) (b x)).card := by
  refine (colour.length.succ.count (P := fun x i => i ∈ Ballot.offsets T (p x) (b x))
    fun π i => offset T (w.lift π) (colour.lift π) i).congr fun x _ => ?_
  rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ?_]
  intro i hi
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
  have eq := congrArg List.length (Finset.mem_filter.mp hz).2
  simp only [Ballot.colour,List.length_map] at eq
  exact Finset.mem_range.mpr (by omega)

theorem label (w : Row p) : Row fun x => Ballot.label T (p x) := by
  have eligible : Search fun x => Ballot.eligible T (p x) :=
    (w.length.options (cut T w) (Ballot.reserve T)).filter fun π c =>
      (offsets T (w.lift π) c).le ((w.lift π).length.div 24)
  refine eligible.least ((cut T w).add (Qty.const (Ballot.reserve T))) ?_
  intro x b hb
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
  simp [Counter.ink]

theorem tagged (w : Row p) : Row fun x => Ballot.tagged T (p x) :=
  w.zip (label T w)

end CellularAutomata.Indexed.Voting
