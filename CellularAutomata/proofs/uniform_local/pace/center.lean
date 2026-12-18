import CellularAutomata.proofs.uniform_local.pace.decode
import CellularAutomata.proofs.uniform_local.centered.equivalence

/-!
# Centered tables need no guesses on a successful path

Record the readout in an extra slot. At the origin, the preferred middle
chain either terminates or returns to an active register at the origin.
Distinguish initial cells separately: at time zero the CA cannot yet
locate the left end.
-/

namespace CellularAutomata.UniformLocal.Diagonal

open CellAutomaton
open Motion (arrival)
open UnitRate (row run_step at_dir)

variable {α β R : Type} (T : Table (Option α) (Option β)) (w : Word α)

private def slots (s : T.Symbolic R) (i : Option T.Slot) :=
  i.elim (T.finish s) s.2

private theorem slots_fill (s : T.Symbolic R) (i : Option T.Slot)
    (f : R → Term (Option β ⊕ Empty)) :
    (slots T s i).fill f = slots T (T.map (Term.fill f) s) i := by
  cases i with
  | none => exact Term.fill_twice (T.read s.1) s.2 f
  | some => rfl

private def watch : Table (Option α) (Option β) where
  Control := T.Control
  Slot := Option T.Slot
  start a := ((T.start a).1,slots T (T.start a))
  step d := ((T.step d).1,fun i => (slots T (T.step d) i).fill
    fun j => .leaf (.inr (j.1,some j.2)))
  read _ := .leaf (.inr none)

private theorem watch_run (t : ℕ) (p : ℤ) :
    ((watch T).run w t p).1 = (T.run w t p).1 ∧
      ∀ i : Option T.Slot, ((watch T).run w t p).2 i = slots T (T.run w t p) i := by
  induction t generalizing p with
  | zero => exact ⟨rfl,fun i => slots_fill T _ _ Empty.elim⟩
  | succ t ih =>
    have control : (fun d => (row (watch T) w t p d).1) = fun d => (row T w t p d).1 := by
      funext d;rw [at_dir,at_dir];exact (ih _).1
    constructor
    · exact congrArg (fun d => (T.step d).1) control
    intro i
    rw [run_step,control]
    let s := T.step (fun d => (row T w t p d).1)
    let f := fun j : Fin 3 × T.Slot => (row T w t p j.1).2 j.2
    let g := fun j : Fin 3 × Option T.Slot => (row (watch T) w t p j.1).2 j.2
    change ((slots T s i).fill _).fill g = slots T (T.map (Term.fill f) s) i
    rw [Term.fill_twice,← slots_fill]
    apply congrArg (fun a => (slots T s i).fill a)
    funext j
    change g (j.1,some j.2) = f j
    unfold g f
    rw [at_dir,at_dir]
    exact (ih _).2 (some j.2)

private def live (P : T.Slot → Prop) (i : Option T.Slot) := i.elim True P

private theorem watch_tracks {P : T.Slot → Prop} (track : T.Tracks P) :
    (watch T).Tracks (live T P) := by
  refine ⟨fun _ => trivial,?_⟩
  intro d i hi
  have mid : (slots T (T.step d) i).follows (fun j => j.1 = 1 ∧ P j.2) := by
    cases i with
    | none => exact Term.follows_fill (track.read _) (track.step d)
    | some j => exact track.step d j hi
  exact Term.follows_fill mid (fun _ h => h)

def home (t : ℕ) (i : T.Slot) := some (decide (t = 0),i)

def tags : CArtTransducer α (T.Slot → Option (Bool × T.Slot)) where
  Q := Bool × Bool × Bool
  embed a := (a.isSome,true,a.isSome)
  δ l m _ := (m.1,false,!l.1 && m.1)
  project s i := if s.2.2 then some (s.2.1,i) else none

theorem tag_at (t : ℕ) (p : ℤ) (i : T.Slot) (inside : arrival t p < w.length) :
    (tags T).comp w t p i =
      if p = 0 ∨ (t = 0 ∧ 0 ≤ p) then home T t i else none := by
  have raw (s : ℕ) (q : ℤ) : ((tags T).nextt w s q).1 = (word_to_config w q).isSome := by
    induction s with
    | zero => rfl
    | succ s ih => rw [nextt_succ,next_apply];exact ih
  unfold arrival at inside
  cases t with
  | zero =>
    change (if (word_to_config w p).isSome then some (true,i) else none) = _
    rw [word_to_config_apply]
    split_ifs <;> simp_all [home]
    omega
  | succ t =>
    rw [comp_apply,nextt_succ,next_apply]
    change (if !((tags T).nextt w t (p-1)).1 && ((tags T).nextt w t p).1
      then some (false,i) else none) = _
    rw [raw,raw,word_to_config_apply,word_to_config_apply]
    split_ifs <;> simp_all [home] <;> omega

private theorem unique {s t : ℕ} {p : ℤ} {i j : T.Slot}
    (inside : arrival s p < w.length) (same : frame s p = t)
    (eq : (tags T).comp w s p j = home T t i) : s = t ∧ p = 0 ∧ j = i := by
  rw [tag_at T w _ _ _ inside] at eq
  split at eq
  · simp only [home,Option.some.injEq,Prod.mk.injEq,decide_eq_decide] at eq
    unfold frame at same
    exact ⟨by omega,by omega,eq.2⟩
  · contradiction

variable [Alphabet α] [Alphabet β]

set_option synthInstance.maxSize 1024

theorem centered_path {P : T.Slot → Prop} (track : T.Tracks P)
    {t : ℕ} {i : T.Slot} {v : Word β} (hi : P i) (le : t < w.length)
    (hit : Stored T w t 0 i v) :
    Path (log T (tags T) w) (t+1) (home T t i) v 0 := by
  induction t using Nat.strong_induction_on generalizing i v with
  | ind t ih =>
    have inside : arrival t 0 < w.length := by simpa [arrival]
    have atHome : (tags T).comp w t 0 i = home T t i := by rw [tag_at T w _ _ _ inside];simp
    let f := log T (tags T) w
    let a := (search T (tags T)).comp w t 0 i
    have here : a ∈ offer (f t) (home T t i) :=
      (entry T _ le _ _).mpr ⟨t,0,i,inside,by simp [frame],atHome,rfl⟩
    have clean : conflict (f t) (home T t i) = 0 := by
      have one : offer (f t) (home T t i) = {a} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨here,?_⟩
        intro b hb
        obtain ⟨s,p,j,ok,same,name,eq⟩ := (entry T _ le _ _).mp hb
        obtain ⟨rfl,rfl,rfl⟩ := unique T w ok same name
        exact eq.symm
      simp [conflict,one]
    have sol : Solves (Earlier T (tags T) w t 0) v a := search_spec T _ w inside hit
    obtain ⟨u,ref,rfl⟩ := sol
    cases key : a.1 with
    | none =>
      rw [key,Option.elim_none] at ref
      subst u
      rw [List.nil_append,← clean]
      exact .stop (by rwa [← key,Prod.mk.eta])
    | some x =>
      rw [key,Option.elim_some] at ref
      obtain ⟨s,p,j,lt,old,gap,label,prev⟩ := ref
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      obtain ⟨l,active,rfl⟩ := search_center T (tags T) w track hi key
      have prevTime : arrival t 0 < w.length := by simp [arrival];omega
      rw [tag_at T w t 0 l prevTime,ite_eq_left (Or.inl rfl)] at key gap label
      have earlier := old.trans_lt inside
      have back : frame s p = t := by simpa [frame] using gap
      obtain ⟨rfl,rfl,rfl⟩ := unique T w earlier back label
      have path := ih s lt active (by omega) prev
      have full := Path.link (x := home T (s+1) i) (z := a.2) (d := 0)
        (by rwa [show s+1+(0 : Fin 2).val = s+1 by rfl,← key,Prod.mk.eta]) path
      unfold f at clean
      simpa only [Fin.val_zero,Nat.add_zero,Nat.zero_add,clean] using full

theorem centered_root {A : Advice α β} (chunk : A.IsChunked) :
    ∃ (U : Table (Option α) (Option β)) (P : U.Slot → Prop) (i : U.Slot),
      U.Tracks P ∧ P i ∧ ∀ w, w ≠ [] → ((U.run w (w.length-1) 0).2 i).close = root (A w) := by
  obtain ⟨V,⟨P,track⟩,ok⟩ := Fractional.restartable_iff_centered_bool.mp
    (Fractional.restartable_iff_chunked.mpr chunk)
  refine ⟨watch V,_,none,watch_tracks V track,trivial,fun w ne => ?_⟩
  rw [(watch_run V w _ _).2]
  exact V.exact_term w ok ne

theorem centered {A : Advice α β} (chunk : A.IsChunked) :
    ∃ U : Table (Option α) (Option β), U.Covers A ∧
      ∃ (X : Type) (_ : Alphabet X) (C : CArtTransducer α (U.Slot → X)),
        ∀ w, w ≠ [] → Reads (log U C w) w.length (A w) 0 := by
  obtain ⟨U,P,i,track,hi,full⟩ := centered_root chunk
  refine ⟨U,fun w ne => ⟨w.length-1,0,by
    simp;exact List.length_pos_of_ne_nil ne,i,full w ne⟩,
    _,inferInstance,tags U,fun w ne => ?_⟩
  have pos := List.length_pos_of_ne_nil ne
  have good := centered_path U w track (t := w.length-1)
    (i := i) (v := A w) hi (by omega) ⟨_,full w ne,by omega⟩
  rw [Nat.sub_add_cancel pos] at good
  exact ⟨_,le_rfl,_,0,good,le_rfl,(Script.later_zero _ _ _ _ le_rfl).le⟩

end CellularAutomata.UniformLocal.Diagonal
