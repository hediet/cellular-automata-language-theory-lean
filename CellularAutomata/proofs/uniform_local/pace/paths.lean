import CellularAutomata.proofs.uniform_local.pace.log

/-!
# The paths induced by an arbitrary exact-term cover

Keep *sets* of distinct answers, not the number of sites reporting them.
Two sites with the same name in a frame may give different answers. We
charge one for such a choice on the path and one for each later frame
that offers the starting name. A path exists without any bound on these
two charges. In particular we do not assume the root occurs at the origin.
-/

namespace CellularAutomata.UniformLocal.Diagonal

open CellAutomaton
open Motion (arrival)

variable {α β X : Type} {k : ℕ}

abbrev Command (k : ℕ) (β X : Type) := Answer k β (Fin 2 × X)
abbrev Page (k : ℕ) (β X : Type) := Finset (X × Command k β X)

variable [Alphabet β] [Alphabet X]

def offer (e : Page k β X) (x : X) : Finset (Command k β X) :=
  (e.filter fun z => z.1 = x).image Prod.snd

theorem mem_offer {e : Page k β X} {x : X} {a : Command k β X} :
    a ∈ offer e x ↔ (x,a) ∈ e := by
  simp [offer]

def conflict (e : Page k β X) (x : X) := if 1 < (offer e x).card then 1 else 0

variable (f : ℕ → Page k β X)

inductive Path : ℕ → X → Word β → ℕ → Prop
  | stop {m x z} (here : (none,z) ∈ offer (f m) x) :
    Path (m+1) x (unpack z) (conflict (f m) x)
  | link {m x z d y u b} (here : (some (d,y),z) ∈ offer (f (m+1+d.val)) x)
      (prev : Path (m+1) y u b) :
    Path (m+1+d.val+1) x (u ++ unpack z) (b + conflict (f (m+1+d.val)) x)

def later (x : X) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => later x m n + if m ≤ n ∧ (offer (f n) x).Nonempty then 1 else 0

def Reads (n : ℕ) (v : Word β) (K : ℕ) :=
  ∃ m ≤ n, ∃ x b, Path f m x v b ∧ b ≤ K ∧ later f x m n ≤ K

variable [Alphabet α]

set_option synthInstance.maxSize 1024

variable (T : Table (Option α) (Option β)) (C : CArtTransducer α (T.Slot → X))

def pages : CArtTransducer α (Page (budget T) β X) :=
  (C ⨂ search T C).map_project (fun a => Finset.univ.image fun i => (a.1 i,a.2 i))

def log (w : Word α) := tape (pages T C) w

theorem log_two : ∃ B : Advice α (Page (budget T) β X), Nonempty B.IsTwoStageAdvice ∧
    ∀ w, B w = (List.range w.length).map (log T C w) :=
  tape_two (pages T C)

variable {w : Word α}

theorem entry {r : ℕ} (inside : r < w.length) (x : X) (a : Command (budget T) β X) :
    a ∈ offer (log T C w r) x ↔
      ∃ t p i, arrival t p < w.length ∧ frame t p = r ∧ C.comp w t p i = x ∧
        (search T C).comp w t p i = a := by
  rw [mem_offer,log,mem_tape _ _ inside]
  have cell (t : ℕ) (p : ℤ) :
      (x,a) ∈ (pages T C).comp w t p ↔
        ∃ i, C.comp w t p i = x ∧ (search T C).comp w t p i = a := by
    change (x,a) ∈ Finset.univ.image (fun i =>
      (((C ⨂ search T C).comp w t p).1 i,((C ⨂ search T C).comp w t p).2 i)) ↔ _
    simp [ca_zip_comp]
  simp only [cell]
  constructor
  · rintro ⟨t,p,le,eq,i,h⟩;exact ⟨t,p,i,le,eq,h⟩
  · rintro ⟨t,p,i,le,eq,h⟩;exact ⟨t,p,le,eq,i,h⟩

theorem path {t : ℕ} {p : ℤ} {i : T.Slot} {v : Word β}
    (inside : arrival t p < w.length) (hit : Stored T w t p i v) :
    ∃ b, Path (log T C w) (frame t p+1) (C.comp w t p i) v b := by
  induction t using Nat.strong_induction_on generalizing p i v with
  | ind t ih =>
    have seen := (entry T C ((frame_bounds t p).1.trans_lt inside) _ _).mpr
      ⟨t,p,i,inside,rfl,rfl,rfl⟩
    obtain ⟨u,ref,rfl⟩ := search_spec T C w inside hit
    cases key : ((search T C).comp w t p i).1 with
    | none =>
      rw [key,Option.elim_none] at ref
      subst u
      rw [List.nil_append]
      refine ⟨_,.stop ?_⟩
      rwa [← key,Prod.mk.eta]
    | some z =>
      rw [key,Option.elim_some] at ref
      obtain ⟨s,q,j,lt,le,gap,eq,prev⟩ := ref
      obtain ⟨b,earlier⟩ := ih s lt (le.trans_lt inside) prev
      rw [eq] at earlier
      rw [show frame t p = frame s q+1+z.1.val by omega]
      refine ⟨_,.link ?_ earlier⟩
      rwa [show frame s q+1+z.1.val = frame t p by omega,Prod.mk.eta,← key,Prod.mk.eta]

def Bounded (A : Advice α β) :=
  T.Covers A ∧ ∃ K, ∀ w, w ≠ [] → Reads (log T C w) w.length (A w) K

theorem of_cover {A : Advice α β} (cover : T.Covers A) (w : Word α) (ne : w ≠ []) :
    ∃ K, Reads (log T C w) w.length (A w) K := by
  obtain ⟨t,p,inside,i,hit⟩ := cover w ne
  change arrival t p < w.length at inside
  obtain ⟨b,h⟩ := path T C inside (i := i) (v := A w) ⟨_,hit,by omega⟩
  exact ⟨_,_,(frame_bounds t p).1.trans_lt inside,_,b,h,le_max_left ..,le_max_right ..⟩

/-- One table, before choosing the auxiliary names, and one two-stage
log per naming machine. Only the charge may still depend on the word. -/
theorem of_uniform {A : Advice α β} (h : A.IsUniformlyLocallySimulatable) :
    ∃ U : Table (Option α) (Option β), U.Covers A ∧
      ∀ (Y : Type) [Alphabet Y] (N : CArtTransducer α (U.Slot → Y)),
        ∃ B : Advice α (Page (budget U) β Y), Nonempty B.IsTwoStageAdvice ∧
          ∀ w, B w = (List.range w.length).map (log U N w) ∧
            (w ≠ [] → ∃ K, Reads (log U N w) w.length (A w) K) := by
  obtain ⟨U,cover⟩ := h.cover
  refine ⟨U,cover,fun Y _ N => ?_⟩
  obtain ⟨B,two,eq⟩ := log_two U N
  exact ⟨B,two,fun w => ⟨eq w,of_cover U N cover w⟩⟩

end CellularAutomata.UniformLocal.Diagonal
