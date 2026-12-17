import CellularAutomata.proofs.advice_theory.fuel.compiler
import CellularAutomata.proofs.advice_theory.fuel.skew
import CellularAutomata.proofs.advice_theory.fields.prefix
import CellularAutomata.proofs.advice_theory.fractional.classes
import CellularAutomata.proofs.advice_theory.middle_not_two_stage

/-!
# Computation with an arbitrary suffix as fuel

Read the number `r` of initial zeros. If the partial function returns `y`,
mark offset `y` after the first one once enough time is available. Before
that, and on divergence, the answer must be blank. The bound for a
successful computation depends on `r`, not on the contents of the suffix.
-/

namespace CellularAutomata.Fuel

open Fractional MarkedPrefix

/-- Stabilization at an absolute position, uniformly over every suffix
after the header. -/
def SettlesAt (A : Advice Bool Bool) (r p : ℕ) (b : Bool) : Prop :=
  ∃ N, ∀ w : Word Bool, w.idxOf true = r → N ≤ w.length → (A w)[p]? = some b

/-- Column `i` of the tape starts `i` cells after the header. -/
def Settles (A : Advice Bool Bool) (r i : ℕ) (b : Bool) : Prop :=
  SettlesAt A r (r+1+i) b

structure OneShot (f : ℕ →. ℕ) (A : Advice Bool Bool) : Prop where
  sound : ∀ w i, (A w)[i]? = some true →
    ∃ y ∈ f (w.idxOf true), i = w.idxOf true + 1 + y
  complete : ∀ r y, y ∈ f r → Settles A r y true

variable {f : ℕ →. ℕ} {A : Advice Bool Bool}

theorem OneShot.variation (h : OneShot f A) (p : Word Bool) :
    (Set.univ.image (fun s : Word Bool => rel_repr A p s)).encard ≤ 2 := by
  classical
  let marked := (List.range p.length).map fun i =>
    decide (∃ y ∈ f (p.idxOf true), i = p.idxOf true + 1 + y)
  let blank := List.replicate p.length false
  have sub : Set.univ.image (fun s : Word Bool => rel_repr A p s) ⊆ {blank,marked} := by
    rintro _ ⟨s,_,rfl⟩
    have len : (rel_repr A p s).length = p.length := by simp [rel_repr]
    have valid (i : ℕ) (hi : i < p.length) (e : (rel_repr A p s)[i]? = some true) :
        ∃ y ∈ f (p.idxOf true), i = p.idxOf true + 1 + y := by
      change ((A (p ++ s)).take p.length)[i]? = _ at e
      rw [List.getElem?_take_of_lt hi] at e
      obtain ⟨y,hy,eq⟩ := h.sound _ _ e
      have start : p.idxOf true = (p ++ s).idxOf true := (List.prefix_append p s).idxOf_eq_of_mem
        (((List.prefix_append p s).mem_iff_idxOf_lt_length true).mpr (by omega))
      rw [start]
      exact ⟨y,hy,eq⟩
    by_cases on : ∃ i : ℕ, i < p.length ∧ (rel_repr A p s)[i]? = some true
    · right
      obtain ⟨i,hi,e⟩ := on
      obtain ⟨y,hy,eq⟩ := valid i hi e
      apply List.ext_getElem (by simp [marked,len])
      intro j hj _
      have hj' := len ▸ hj
      simp only [marked,List.getElem_map,List.getElem_range]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,← Option.some_inj,← List.getElem?_eq_getElem hj]
      constructor
      · exact valid j hj'
      · rintro ⟨z,hz,rfl⟩
        have := Part.mem_unique hy hz
        rwa [show p.idxOf true + 1 + z = i by omega]
    · left
      apply List.ext_getElem (by simp [blank,len])
      intro i hi _
      rw [List.getElem_replicate]
      apply Bool.eq_false_iff.mpr
      intro e
      exact on ⟨i,len ▸ hi,by rw [List.getElem?_eq_getElem hi,e]⟩
  refine (Set.encard_mono sub).trans ((Set.encard_insert_le _ _).trans ?_)
  rw [Set.encard_singleton,one_add_one_eq_two]

theorem OneShot.finite (h : OneShot f A) : A.finite_future_variation :=
  ⟨2,by simpa using h.variation⟩

def output (P : Net Unit Unit) : Advice Bool Bool where
  f w := (List.range w.length).map fun i : ℕ => (Skew.machine P).comp w (w.length-1) i

def output_rt (P : Net Unit Unit) : (output P).IsRtAdvice := ⟨Skew.machine P,fun _ => rfl⟩

private theorem entry (P : Net Unit Unit) (w : Word Bool) (i : ℕ) (hi : i < w.length) :
    (output P w)[i]? = some true ↔
      let s := P.next^[(w.length-1-(i+1))/2] (P.initial (fun _ => w.idxOf true))
      i < w.length-1 ∧ P.done s.1 ∧ s.2 (P.out ()) = i := by
  rw [List.getElem?_eq_getElem (show i < (output P w).length by simpa)]
  simp only [output,List.getElem_map,List.getElem_range,Option.some_inj]
  exact Skew.readout P (w := w) (List.length_pos_iff.mp (by omega)) _ _

/-- The isolated transducer already runs on the real-time spatial slice.
Only the subsequent fractional restriction is used for RT elimination. -/
theorem realize (hf : Partrec f) : ∃ F : Advice Bool Bool, Nonempty F.IsRtAdvice ∧ OneShot f F := by
  obtain ⟨P,spec⟩ := compile (hf.map Primrec.nat_add.to_comp)
  refine ⟨output P,⟨output_rt P⟩,?_,?_⟩
  · intro w i e
    have hi : i < w.length := by
      by_contra! hi
      rw [List.getElem?_eq_none (by simpa using hi : (output P w).length ≤ i)] at e
      contradiction
    obtain ⟨_,done,bit⟩ := (entry P w i hi).mp e
    obtain ⟨z,hz,eq⟩ := (spec (w.idxOf true) i).mp
      ⟨_,⟨_,rfl⟩,done,funext fun u => by cases u; exact bit⟩
    obtain ⟨y,hy,rfl⟩ := (Part.mem_map_iff _).mp hz
    exact ⟨y,hy,by omega⟩
  · intro r y hy
    let i := r+1+y
    obtain ⟨s,⟨k,hk⟩,d,o⟩ := (spec r i).mpr ⟨r+y,Part.mem_map _ hy,by unfold i; omega⟩
    refine ⟨i+2+2*k,?_⟩
    intro w hr hn
    apply (entry P w i (by omega)).mpr
    have budget : k ≤ (w.length-1-(i+1))/2 := by omega
    rw [hr,← Nat.sub_add_cancel budget,Function.iterate_add_apply,hk,
      Function.iterate_fixed (P.fixed s d)]
    exact ⟨by omega,d,congrFun o ()⟩

theorem SettlesAt.restrict {r i : ℕ} {b : Bool} (h : SettlesAt A r i b) (band : Band) :
    SettlesAt (prefixTransform band.selector.lengths A false) r i b := by
  let l := band.selector.lengths
  obtain ⟨N,hN⟩ := h
  obtain ⟨cutoff,hc⟩ := band.grid.eventually_aligned (N+r+1+i)
  refine ⟨cutoff,?_⟩
  intro w hr hn
  obtain ⟨pos,dvd⟩ := hc w.length hn
  have room : N+r+1+i < l w.length := (Nat.lt_two_pow_self (n := N+r+1+i)).trans_le
    (Nat.le_of_dvd pos dvd)
  rw [prefixTransform_getElem?_of_lt_selected l A false w _ (by omega)]
  apply hN
  · have pref := w.take_prefix (l w.length)
    exact (pref.idxOf_eq_of_mem ((pref.mem_iff_idxOf_lt_length true).mpr
      (by rw [selectedPrefix_length]; omega))).trans hr
  · rw [selectedPrefix_length]; omega

theorem Settles.restrict {r i : ℕ} {b : Bool} (h : Settles A r i b) (band : Band) :
    Settles (prefixTransform band.selector.lengths A false) r i b :=
  SettlesAt.restrict h band

theorem OneShot.restrict (h : OneShot f A) (band : Band) :
    OneShot f (prefixTransform band.selector.lengths A false) := by
  let l := band.selector.lengths
  constructor
  · intro w i e
    have hi : i < w.length := by
      by_contra! hi
      rw [List.getElem?_eq_none (by simpa only [advice_len] using hi :
        (prefixTransform band.selector.lengths A false w).length ≤ i)] at e
      contradiction
    rw [prefixTransform_getElem?_spec _ _ _ _ _ hi] at e
    split at e
    next hin =>
      obtain ⟨y,hy,eq⟩ := h.sound _ _ e
      have mem : true ∈ w.take (l w.length) := List.idxOf_lt_length_iff.mp (by
        rw [selectedPrefix_length]; unfold l; omega)
      rw [← (w.take_prefix _).idxOf_eq_of_mem mem]
      exact ⟨y,hy,eq⟩
    next => contradiction
  · exact fun r y hy => (h.complete r y hy).restrict band

/-- A single program works for every band. It also works simultaneously
on any number of independently started fields. -/
theorem construct (hf : Partrec f) (band : Band) :
    ∃ A : Advice Bool Bool, OneShot f A ∧ A ∈ prefixLTAdvices band Bool Bool ∧
      (Fields.each A).IsThreeStage := by
  obtain ⟨F,⟨rt⟩,h⟩ := realize hf
  exact ⟨_,h.restrict band,⟨F,false,⟨rt.toLtAdvice⟩,rfl⟩,Fields.band_threeStage band rt.toLtAdvice false⟩

end CellularAutomata.Fuel
