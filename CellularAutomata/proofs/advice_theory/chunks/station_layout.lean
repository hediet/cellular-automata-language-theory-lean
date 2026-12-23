import CellularAutomata.proofs.advice_theory.chunks.station_layout_prefixes
import CellularAutomata.proofs.uniform_local.packing.ports

/-!
# Printing the extraction group after the divider chain

The `j`th spelling and its tap use the same offset `G-1-j`. Truncate
the one-hot mask to the spelling; a missing digit leaves the mask cold
and writes a distinct blank key at the tap. The entry, gaps and data
are part of the printed receiver layout.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {A X : Type} {J : ℕ → List X} {r : X → Rectangle}

namespace StationLayout

variable {g b : X → ℕ} {v : X → Word Bool}

private theorem positions (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

private theorem Copies.count (h : Copies J g v) :
    Meter J fun x => (indices g x).length := by simpa [indices] using h.bits

private theorem Copies.digits (h : Copies J g v) :
    Frames (rows J (indices g)) fun i => v i.1 := by
  refine h.word.scatter h.count (h.cost.mono fun x => ?_) ?_
  · simp only [indices,List.length_map,List.length_range]
    exact Nat.mul_le_mul_left _ (h.short x)
  intro x i hi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  rfl

private theorem Copies.offset (h : Copies J g v) :
    Meter (rows J (indices g)) fun i => g i.1-1-i.2 := by
  have size : Meter (rows J (indices g)) fun i => g i.1 := by
    refine h.bits.scatter h.bits h.cost (by simp [indices]) ?_
    intro x i hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    rfl
  exact (size.sub (size.const 1)).sub (h.bits.indices h.cost)

private def stencil (n j : ℕ) :=
  List.replicate (n-1-j) false ++ ([true] ++ List.replicate j false)

private theorem long (n j : ℕ) : n ≤ (stencil n j).length := by simp [stencil]; omega

private theorem select {n j p : ℕ} (hp : p < (stencil n j).length) :
    (stencil n j)[p] = decide (p = n-1-j) := by
  unfold stencil at *
  rcases lt_trichotomy p (n-1-j) with before|rfl|after
  · rw [List.getElem_append_left (by simpa using before),List.getElem_replicate]
    simp [before.ne]
  · rw [List.getElem_append_right (by simp)]
    simp
  rw [List.getElem_append_right (by simpa using after.le),
    List.getElem_append_right (by simp;omega),List.getElem_replicate]
  simp [after.ne']

private def spelling (β : Type) (n j : ℕ) (w : Word Bool) : Word (Rectangle.Wire β) :=
  (w.zip ((stencil n j).take w.length)).map fun z => some (Rectangle.digit z.1,some z.2)

private theorem spelling_eq (β : Type) {n : ℕ} {w : Word Bool} (short : w.length ≤ n)
    (j : Fin n) :
    spelling β n j.val w =
      (Station.marked (w.map Rectangle.digit) n n (Station.hot j)).map some := by
  have fit := short.trans (long n j.val)
  apply List.ext_getElem (by simp [spelling,min_eq_left fit])
  intro p hp _
  have inside : p < w.length := by simpa [spelling,min_eq_left fit] using hp
  have live : n ≤ p+n ∧ p < n := by omega
  have eq : j.val = n-(p+1) ↔ p = n-1-j.val := by omega
  simp only [spelling,List.getElem_map,List.getElem_zip,List.getElem_take,select,
    Station.marked,List.getElem_ofFn,Station.ink,dite_eq_left live,Station.hot,Fin.ext_iff]
  simp [eq]

private theorem Copies.calls {β : Type} [Alphabet β] (h : Copies J g v) :
    Printed J fun x => Script.each (List.finRange (g x)) fun j =>
      Script.call ((Station.marked ((v x).map (Rectangle.digit (β := β)))
        (g x) (g x) (Station.hot j)).map some) := by
  have mask : Frames (rows J (indices g)) fun i => stencil (g i.1) i.2 :=
    (h.offset.fill false).append
      ((h.digits.const [true]).append ((h.bits.indices h.cost).fill false))
  have wires : Frames (rows J (indices g)) fun i => spelling β (g i.1) i.2 (v i.1) := by
    refine (h.digits.zip (mask.take h.digits.length) ?_).map _
    intro i
    rw [List.length_take,min_eq_left ((h.short i.1).trans (long ..))]
  have printed := ((Printed.write wires).seq (Printed.probe wires)).each h.count
  intro m p
  refine (printed m p).congr fun x => ?_
  simp only [indices,positions,Script.each,List.foldr_map,spelling_eq β (h.short x),Script.call]

private theorem each_records (g : X → ℕ) (x : X) (f : X → Word Bool → Script A) :
    Script.each (records g x) (fun y => f y.1 (name g y)) =
      Script.each (Fan.prefixes (g x)) (f x) := by
  have original : (Fan.prefixes (g x)).map (fun u => u.take (g x)) = Fan.prefixes (g x) := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    exact fun _ h => List.take_of_length_le (Fan.mem_prefixes.mp h)
  conv => rhs; arg 1; rw [← original]
  simp only [Script.each,records,name,List.foldr_map]

private theorem first [Alphabet A] {w : X → Word A} (h : Frames J w) :
    Frames J fun x => [(w x).head?] := by
  refine (((h.map some).append (h.const [none])).take (h.length.const 1)).congr fun x => ?_
  cases w x <;> rfl

private theorem zero (h : Meter J g) : Frames J fun x => [decide (g x = 0)] := by
  refine ((first h.units).map Option.isNone).congr fun x => ?_
  cases g x <;> rfl

private abbrev Mask := Station.Cursor.Tag (Station.Cursor.Files Unit Unit)

private def tap (w : Word Bool) (n j : ℕ) : Mask :=
  .tap (decide (j = 0)) w[n-1-j]? (fun _ _ => none)

private theorem Copies.taps (h : Copies J g v) :
    Frames (rows J (indices g)) fun i => [tap (v i.1) (g i.1) i.2] := by
  have keys := first (h.digits.drop h.offset)
  refine (((zero (h.bits.indices h.cost)).zip keys (by simp)).map fun z =>
    (.tap z.1 z.2 (fun _ _ => none) : Mask)).congr fun i => ?_
  simp [tap,List.head?_drop]

set_option synthInstance.maxSize 2048 in
private theorem data (bits : Meter J g) (storage : Meter J b) (live : ∀ x, 0 < b x) :
    Frames J fun x => List.ofFn fun i : Fin (b x) => (.data (decide (g x+i.val = 0)) : Mask) := by
  refine (((zero bits).map fun z => (.data z : Mask)).append
    ((storage.sub (storage.const 1)).fill (.data false))).congr fun x => ?_
  have := live x
  apply List.ext_getElem (by simp;omega)
  intro i _ _
  cases i <;> simp

set_option synthInstance.maxSize 2048 in
private theorem Copies.tags (h : Copies J g v) (storage : Meter J b) (live : ∀ x, 0 < b x) :
    Frames J fun x => Station.Cursor.row (v x) (.gap : Mask) .entry
      (fun j : Fin (g x) => tap (v x) (g x) j.val)
      (fun i : Fin (b x) => .data (decide (g x+i.val = 0))) := by
  have gaps := (h.digits.length.add (h.digits.length.const 1)).fill (.gap : Mask)
  have middle := (gaps.append h.taps).join h.count
  refine (((h.word.const [(.entry : Mask)]).append middle).append
    (data h.bits storage live)).congr fun x => ?_
  simp only [Station.Cursor.row,indices,positions,List.flatMap_map]
  rfl

end StationLayout

open StationLayout

theorem Printed.stationRows {β : Type} [Alphabet β] (ok : ∀ x, (r x).Valid)
    (G : Meter J fun x => (r x).G) (L : Meter J fun x => (r x).L)
    (power : Meter J fun x => 2^(r x).G)
    (cost : Fits J fun x => 2^(r x).G*((r x).G*(r x).G+(r x).L)) :
    Printed J fun x => Script.each (Fan.prefixes (r x).G) (Rectangle.Extract.row (r x) β) := by
  obtain ⟨count,storage,h⟩ := enumerate G L power (fun x => (ok x).group.2)
    (fun x => (ok x).live) cost
  let g (x : X) := (r x).G
  have row : Printed (rows J (records g)) fun i =>
      Rectangle.Extract.row (r i.1) β (name g i) :=
    (h.calls (β := β)).seq (Printed.write (storage.fill none))
  intro m p
  refine (row.each count m p).congr fun x => ?_
  exact congrArg (fun s => Script.code m s p)
    (each_records g x (fun y => Rectangle.Extract.row (r y) β))

set_option synthInstance.maxSize 2048 in
theorem Frames.stationTags (ok : ∀ x, (r x).Valid)
    (G : Meter J fun x => (r x).G) (L : Meter J fun x => (r x).L)
    (power : Meter J fun x => 2^(r x).G)
    (cost : Fits J fun x => 2^(r x).G*((r x).G*(r x).G+(r x).L)) :
    Frames J fun x => Station.Cursor.tags (r x).G (r x).L (σ := Unit) (E := Unit)
      (fun _ _ _ _ => none) := by
  obtain ⟨count,storage,h⟩ := enumerate G L power (fun x => (ok x).group.2)
    (fun x => (ok x).live) cost
  refine ((h.tags storage (fun i => (ok i.1).live)).join count).congr fun x => ?_
  simp only [records,List.flatMap_map,Station.Cursor.tags,Station.Cursor.tape,List.map_flatMap]
  refine List.flatMap_congr fun w hw => ?_
  simp only [name,List.take_of_length_le (Fan.mem_prefixes.mp hw),
    Station.Cursor.image,Station.Cursor.row_map]
  rfl

end CellularAutomata.Advice.Unary
