import CellularAutomata.proofs.uniform_local.packing.launches

/-!
# A packing diagram from an arbitrary opaque table

There is no bound on copies or on changes of direction. Lines without
a launch in the selected bin are given distinct dummy positions outside
the cone. Every path charged by the diagram is an actual table path.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open MovingCuts Classical

variable {α β ι : Type} {T : Table (Option α) (Option β)} {w : Word α}
    {n D m v d : ℕ} {y : Word β}

def Displays (T : Table (Option α) (Option β)) (w : Word α) (d : ℕ)
    (y : Word β) (z : Place T.Slot) :=
  Inside T w z ∧ (read T w z).payload <+: y ∧
  2*y.length < 2*(read T w z).payload.length + d ∧
  read T w z = tip (read T w z).height (read T w z).payload

private def tailCode (s : ℕ) (y : Word β) (i : Fin s) := y[y.length-s+i.val]?

private theorem recover {x u : Word β} {s : ℕ} (len : x.length = y.length)
    (a : u <+: x) (b : u <+: y) (near : x.length-u.length < s)
    (same : tailCode s x = tailCode s y) : x = y := by
  apply List.ext_getElem?
  intro j
  by_cases pre : j < u.length
  · have left := congrArg (fun v => v[j]?) (List.prefix_iff_eq_take.mp a)
    have right := congrArg (fun v => v[j]?) (List.prefix_iff_eq_take.mp b)
    simp only [List.getElem?_take,ite_eq_left pre] at left right
    exact left.symm.trans right
  by_cases large : x.length ≤ j
  · rw [List.getElem?_eq_none large,List.getElem?_eq_none (by omega)]
  let i : Fin s := ⟨j-(x.length-s),by omega⟩
  have eq := congrFun same i
  simp only [tailCode,i,← len,Nat.add_sub_of_le (show x.length-s ≤ j by omega)] at eq
  exact eq

variable [Fintype ι] {words : ι → Word β} {r : ι → Route T.Slot}
    {A : Finset (Launch ι)}

private theorem arrange (inj : Function.Injective words) (len : ∀ i, (words i).length = n)
    (ok : ∀ a ∈ A, v ≤ a.1 ∧ a.1 ≤ v+m ∧ Clear T w n D m (words a.2) (r a.2) a.1) :
    ∃ X : ℕ → ι → ℤ, Lines X (Fintype.card T.Slot) ∧
      ∀ a ∈ A, ((r a.2).site a.1).1 = X a.1 a.2 := by
  let c (s : ℕ) := max v (min (v+m) s)
  let live (i : ι) := ∃ t, (t,i) ∈ A
  let idle (i : ι) : ℤ := w.length + (Fintype.equivFin ι i).val
  let X (s : ℕ) (i : ι) := if live i then ((r i).site (c s)).1 else idle i
  have atSite (s i) (h : live i) :
      X s i < (w.length : ℤ) ∧
      (read T w (c s,X s i,((r i).site (c s)).2)).payload = words i := by
    obtain ⟨t,ht⟩ := h
    obtain ⟨lo,hi,clear⟩ := ok (t,i) ht
    change v ≤ t at lo
    change t ≤ v+m at hi
    obtain ⟨high,inside,eq⟩ := clear.showAt (c s) (by dsimp [c]; omega) (by dsimp [c]; omega)
    change c s + ((r i).site (c s)).1.natAbs < w.length at inside
    rw [show X s i = ((r i).site (c s)).1 from ite_eq_left ⟨t,ht⟩]
    refine ⟨by omega,?_⟩
    change (read T w (c s,(r i).site (c s))).payload = words i
    exact (congrArg Term.payload eq).trans (tip_payload _ _ ((len i).le.trans high))
  refine ⟨X,⟨?_,?_⟩,?_⟩
  · intro s i
    by_cases h : live i
    case neg => simp [X,h]
    obtain ⟨t,ht⟩ := h
    obtain ⟨lo,hi,clear⟩ := ok (t,i) ht
    change v ≤ t at lo
    change t ≤ v+m at hi
    simp only [X,ite_eq_left (show live i from ⟨t,ht⟩)]
    rcases show c (s+1) = c s ∨ c (s+1) = c s+1 by unfold c; omega with eq|eq
    · rw [eq]; omega
    rw [eq]
    exact clear.speed _ (by dsimp [c]; omega) (by dsimp [c] at *; omega)
  · intro s z
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun i => ((r i).site (c s)).2)
      (fun _ _ => Finset.mem_univ _) ?_
    intro i hi j hj eq
    have same := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have out (k) (h : ¬live k) : (w.length : ℤ) ≤ X s k := by
      simp [X,h,idle]
    by_cases li : live i
    · have lj : live j := by
        by_contra no
        have := (atSite s i li).1
        have := out j no
        omega
      have a := (atSite s i li).2
      dsimp only at eq
      rw [same,eq,(atSite s j lj).2] at a
      exact inj a.symm
    have lj : ¬live j := by
      intro yes
      have := (atSite s j yes).1
      have := out i li
      omega
    simp only [X,ite_eq_right li,ite_eq_right lj,idle] at same
    exact (Fintype.equivFin ι).injective (Fin.ext (by omega))
  intro a ha
  obtain ⟨lo,hi,_⟩ := ok a ha
  simp only [X,ite_eq_left (show live a.2 from ⟨a.1,ha⟩),c,min_eq_right hi,max_eq_right lo]

private theorem paths [Alphabet α] [Alphabet β] (cost : Bounds T D)
    (le : d ≤ n) (room : scale D ≤ d) (len : y.length = n)
    {a : ℕ} {f : Route T.Slot} (safe : Clear T w n D (n/scale D) y f a) :
    ∃ z : ℕ → ℤ × T.Slot, z a = f.site a ∧
      Walk (fun t => (z t).1) (a-d/scale D) a ∧
      ∀ s ∈ short (d/scale D) a,
        From T w y (f.level a) (2*D*(a-s)) (s,z s) ∧ Displays T w d y (s,z s) := by
  obtain ⟨wide,time,hit⟩ := safe.showAt a (Nat.sub_le ..) (Nat.le_add_right ..)
  have small : d/scale D ≤ n/scale D := Nat.div_le_div_right le
  have step : 4*(D*(d/scale D)) < d := by
    have size : 100*(D*(d/scale D)) ≤ d := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 (Nat.le_succ D))).trans
        (Nat.mul_div_le d (scale D))
    unfold scale at room
    omega
  have h := Nat.mul_le_mul_left D small
  have high := safe.high
  obtain ⟨z,eq,speed,trace⟩ := left_path (m := d/scale D) cost
    (p := (f.site a).1) (i := (f.site a).2) (t := a) (H := f.level a)
    (w := w) (y := y) hit time (by omega) (by omega) (by omega)
  refine ⟨z,eq,speed,fun s hs => ?_⟩
  have found := trace s hs
  have := Finset.mem_Icc.mp hs
  have := Nat.mul_le_mul_left D (show a-s ≤ d/scale D by omega)
  have gap := found.missing
  rw [Nat.mul_assoc] at gap
  exact ⟨found,found.inside,found.part,by omega,found.term⟩

theorem prepare [Alphabet α] [Alphabet β] (cost : Bounds T D)
    (shorter : w.length ≤ n) (le : d ≤ n) (room : scale D ≤ d)
    (inj : Function.Injective words) (early : ∀ i, Early T w n (words i))
    (S : Finset (Place T.Slot)) (collect : ∀ i z, Displays T w d (words i) z → z ∈ S) :
    ∃ P : Diagram ι T.Slot, n*Fintype.card ι ≤ bins D*bins D*P.starts.card ∧
      P.Valid n (d/scale D) (2*D) (Fintype.card (Option β)) S := by
  have len (i) := (early i).1
  obtain ⟨r,v,A,dense,ok,separate⟩ := common_bin cost shorter (room.trans le) words early
  obtain ⟨X,lines,place⟩ := arrange inj len ok
  choose! path start speed track using fun a (ha : a ∈ A) =>
    paths cost le room (len a.2) (ok a ha).2.2
  let P : Diagram ι T.Slot := ⟨X,A,path,fun z => n-(read T w z).payload.length⟩
  have view (a) (ha : a ∈ A) (z) (used : P.Uses (d/scale D) a z) :
      From T w (words a.2) ((r a.2).level a.1) (2*D*(a.1-z.1)) z := by
    have eq : (z.1,path a z.1) = z := Prod.ext rfl used.2
    exact eq ▸ (track a ha _ used.1).1
  have one (a) (ha : a ∈ A) (c) (hc : c ∈ A) (z)
      (u : P.Uses (d/scale D) a z) (g : P.Uses (d/scale D) c z) (same : a.2 = c.2) :
      a = c := by
    have e := (view a ha z u).level
    have f := (view c hc z g).level
    rw [len] at e f
    exact separate a ha c hc same (by omega)
  refine ⟨P,dense,⟨lines,?_,?_,speed,?_,one,?_⟩⟩
  · intro a ha
    have h := (ok a ha).2.2.time
    exact ⟨(Nat.div_le_div_right le).trans h.1,h.2⟩
  · intro a ha
    exact (congrArg Prod.fst (start a ha)).trans (place a ha)
  · intro a ha t ht
    obtain ⟨fromA,see⟩ := track a ha t ht
    have h := fromA.missing
    rw [len] at h
    exact ⟨collect _ _ see,Nat.sub_le_iff_le_add'.mpr h⟩
  intro s z hz
  let B := A.filter fun a => P.Uses (d/scale D) a z
  let code (a : ↥B) := tailCode s (words a.val.2)
  have inject : Function.Injective code := by
    rintro ⟨a,ha⟩ ⟨c,hc⟩ eq
    obtain ⟨ma,ua⟩ := Finset.mem_filter.mp ha
    obtain ⟨mc,uc⟩ := Finset.mem_filter.mp hc
    apply Subtype.ext
    apply one a ma c mc z ua uc
    exact inj (recover ((len _).trans (len _).symm) (view a ma z ua).part (view c mc z uc).part
      (by rw [len]; exact hz) eq)
  have bound := Fintype.card_le_of_injective code inject
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at bound
  exact bound

end CellularAutomata.UniformLocal.Pace.Packing
