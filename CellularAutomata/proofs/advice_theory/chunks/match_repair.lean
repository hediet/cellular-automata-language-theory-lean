import CellularAutomata.proofs.advice_theory.chunks.matching
import CellularAutomata.proofs.advice_theory.chunks.singles
import CellularAutomata.proofs.uniform_local.packing.extraction

/-!
# Output-sensitive repair of missing packets

Subtract the stored length from the requested length before expanding
the tape. Only missing packets get position rows. In each row, try all
letters on sibling branches, then zip their tap bits with the same fixed
alphabet list and keep the unique successful letter.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {X β : Type} {J : ℕ → List X} {G L d : X → ℕ} {key : X → Word Bool}

def mask (l i : ℕ) (v : β) : Word (Option β) :=
  (List.range l).map fun j => if j = i then some v else none

namespace Repair

open Script

private def query (k : Word Bool) (l i : ℕ) (v : β) :=
  k.map Rectangle.digit ++ (mask l i v).map (fun a => Rectangle.key (.check a))

private def trials (vs : List β) (k : Word Bool) (l i : ℕ) :=
  each vs fun v => call (query k l i v)

private def script (vs : List β) (k : Word Bool) (l n : ℕ) :=
  (List.range n).foldr (fun i tail => seq (trials vs k l i) tail) (write [])

private theorem shallow (vs : List β) (k : Word Bool) (l n : ℕ) :
    (script vs k l n).depth ≤ 1 := by
  unfold script
  induction List.range n with
  | nil => exact Nat.zero_le _
  | cons _ _ ih => exact max_le (depth_each (d := 0) fun _ _ => le_rfl) ih

private theorem order (vs : List β) (k : Word Bool) (l n : ℕ) :
    ((script vs k l n).visit []).2 =
      (List.range n).flatMap fun i => vs.map (query k l i) := by
  unfold script trials
  induction List.range n with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldr_cons,Script.visit,visit_each,call_visit,List.nil_append,
      ← List.map_eq_flatMap,List.flatMap_cons,ih]

private theorem mark (l i : ℕ) (v : β) :
    (List.replicate i none ++ ([some v] ++ List.replicate l none)).take l = mask l i v := by
  unfold mask
  apply List.ext_getElem (by simp; omega)
  intro j _ _
  rw [List.getElem_take,List.getElem_map,List.getElem_range]
  rcases lt_trichotomy j i with before|rfl|after
  · rw [List.getElem_append_left (by simpa using before),List.getElem_replicate,ite_eq_right before.ne]
  · rw [List.getElem_append_right (by simp)]
    simp
  rw [List.getElem_append_right (by simpa using after.le),
    List.getElem_append_right (by simp; omega),List.getElem_replicate,ite_eq_right after.ne']

private theorem letters (w : Word β) :
    (List.range w.length).flatMap (fun i => w[i]?.toList) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simpa using congrArg (List.cons a) ih

variable [Alphabet β]

private theorem row (keys : Frames J key) (width : Meter J L) (ix : Meter J d) (vs : List β) :
    Printed J fun x => trials vs (key x) (L x) (d x) := by
  induction vs with
  | nil => exact Printed.write (keys.const [])
  | cons v vs ih =>
    have blank := width.fill (none : Option β)
    have gates : Frames J fun x => mask (L x) (d x) v :=
      (((ix.fill none).append ((blank.const [some v]).append blank)).take width).congr
        fun x => mark _ _ _
    have w : Frames J fun x => query (key x) (L x) (d x) v :=
      (keys.map Rectangle.digit).append (gates.map fun a => Rectangle.key (.check a))
    exact (((Printed.write w).seq (Printed.probe w)).branch).seq ih

private theorem printed (keys : Frames J key) (width : Meter J L) (n : Meter J d)
    (small : ∀ x, (key x).length ≤ L x) (cost : Fits J fun x => d x*L x)
    (ix : Meter (rows J (indices d)) fun i => i.2) (vs : List β) :
    Printed J fun x => script vs (key x) (L x) (d x) := by
  have count : Meter J fun x => (indices d x).length := by simpa [indices] using n
  have k : Frames (rows J (indices d)) fun i => key i.1 := by
    refine keys.scatter count (cost.mono ?_) ?_
    · intro x
      simpa [indices] using Nat.mul_le_mul_left (d x) (small x)
    intro x i hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    rfl
  have l : Meter (rows J (indices d)) fun i => L i.1 :=
    width.scatter n cost (by simp [indices]) fun _ _ hi => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; rfl
  intro m p
  refine (((row k l ix vs) m p).join count).congr fun x => ?_
  rw [indices,List.flatMap_map]
  change _ = code m (script vs (key x) (L x) (d x)) p
  unfold script
  induction List.range (d x) with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons,List.foldr_cons,Script.code,ih]

private theorem decode (vs : List β) (unique : vs.Nodup) (full : ∀ v, v ∈ vs) (a : Option β) :
    (vs.zip (vs.map fun v => decide (a = some v))).filterMap
      (fun p => if p.2 then some p.1 else none) = a.toList := by
  have zip := List.zip_map' (l := vs) (f := id) (g := fun v => decide (a = some v))
  rw [List.map_id] at zip
  rw [zip,List.filterMap_map]
  cases a with
  | none => simp
  | some a =>
    obtain ⟨u,w,rfl⟩ := List.append_of_mem (full a)
    rw [List.nodup_append',List.nodup_cons] at unique
    have miss (s : List β) (ne : a ∉ s) :
        s.filterMap (fun b => if a = b then some b else none) = [] :=
      List.filterMap_eq_nil_iff.mpr fun b hb => ite_eq_right fun eq : a = b => ne (eq.symm ▸ hb)
    have left : a ∉ u := fun ha => unique.2.2 ha (by simp)
    simp [miss u left,miss w unique.2.1.1]

end Repair

open Repair

theorem Frames.repairKeys [Alphabet β] {stored want : X → Word β}
    {test : X → Word (Rectangle.Label β) → Bool}
    (keys : Frames J key) (saved : Frames J stored) (width : Meter J L)
    (bits : ∀ x, (key x).length = G x) (le : ∀ x, G x ≤ L x)
    (size : ∀ x, (want x).length = L x)
    (sound : ∀ x, stored x = [] ∨ stored x = want x)
    (cost : Fits J fun x => if stored x = [] then L x*L x else 0)
    (probe : ∀ f : X → Script (Rectangle.Label β), Printed J f → (∀ x, (f x).depth ≤ 1) →
      Printable fun b => (J b).flatMap fun x => ((f x).visit []).2.map (test x))
    (spec : ∀ x i v, i < L x →
      test x ((key x).map Rectangle.digit ++
        (mask (L x) i v).map (fun a => Rectangle.key (.check a))) =
        decide ((want x)[i]? = some v)) :
    Frames J want := by
  let d (x) := L x - (stored x).length
  have n : Meter J d := width.sub saved.length
  have short (x) : d x ≤ L x := Nat.sub_le ..
  have paid : Fits J fun x => d x*L x := cost.mono fun x => by
    by_cases empty : stored x = []
    · simp [d,empty]
    simp [d,(sound x).resolve_left empty,size]
  have ix := n.indices (paid.mono fun x => Nat.mul_le_mul_left _ (short x))
  let vs := (Finset.univ : Finset β).toList
  have taps := probe _ (printed keys width n (fun x => (bits x).le.trans (le x)) paid ix vs)
    (fun _ => shallow ..)
  let bitsAt (p : X × ℕ) := vs.map fun v => decide ((want p.1)[p.2]? = some v)
  have values := ix.units.const vs
  have replies : Frames (rows J (indices d)) bitsAt := by
    refine values.fill (by simp [bitsAt]) (taps.congr fun b => ?_)
    simp only [rows,indices,List.flatMap_assoc,List.flatMap_map,order,List.map_flatMap,List.map_map]
    refine List.flatMap_congr fun x _ => List.flatMap_congr fun i hi => List.map_congr_left fun v _ => ?_
    exact spec x i v ((List.mem_range.mp hi).trans_le (short x))
  have result : Frames (rows J (indices d)) fun p => (want p.1)[p.2]?.toList :=
    ((values.zip replies (by simp [bitsAt])).filterMap
      (fun p => if p.2 then some p.1 else none)).congr fun _ =>
        decode vs (Finset.nodup_toList _) (by simp [vs]) _
  have count : Meter J fun x => (indices d x).length := by simpa [indices] using n
  refine (saved.append (result.join count)).congr fun x => ?_
  rw [indices,List.flatMap_map]
  rcases sound x with empty|hit
  · simpa [d,empty,size] using letters (want x)
  simp [d,hit,size]

end CellularAutomata.Advice.Unary
