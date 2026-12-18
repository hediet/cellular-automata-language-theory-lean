import CellularAutomata.proofs.uniform_local.pace.recovery
import CellularAutomata.proofs.uniform_local.pace.center

/-!
# A two-frame cut through a register history

If the reading has not finished yet, either the history is still silent
or one of the last two frames of the input prefix contains its entire
past. Thus a bound on distinct histories in *one* frame suffices for
late covers. There is no bound on the number of sites reporting them,
and the successful register may move arbitrarily far along a frame.
-/

namespace CellularAutomata.UniformLocal.Diagonal.History

open CellAutomaton FiniteStateTransducer
open Motion (arrival)

variable {α β : Type} [Alphabet α] [Alphabet β]
    (T : Table (Option α) (Option β)) (C : Selector T)

def allSlots : Selector T := ⟨Unit,fun _ _ _ => (),fun _ => (),fun _ _ => true⟩

/-- Follow a single chain of references. A stop needs no earlier register. -/
inductive Tracked (w : Word α) : ℕ → Line T → Prop
  | step {r : ℕ} {a : Step T (Line T)} (on : Shown T C w r (write T r a))
      (prev : 0 < r → ∀ x, a.1 = some x →
        Tracked w (r-(x.1.val+1)) x.2) : Tracked w r (write T r a)

def Narrow :=
  ∃ (I : Type) (_ : Fintype I) (bank : Word α → ℕ → I → Line T),
    ∀ w r, r < w.length → ∀ h, Shown T C w r h → ∃ i, bank w r i = h

def LateCover (A : Advice α β) (L : ℕ) :=
  ∀ w, w ≠ [] → ∃ t p i, arrival t p < w.length ∧
    ((T.run w t p).2 i).close = root (A w) ∧ w.length ≤ frame t p + L + 2 ∧
    Tracked T C w (frame t p) (line T w t p i)

variable {T C} {w u : Word α} {r : ℕ} {h : Line T} {A : Advice α β}

theorem tracked {t : ℕ} {p : ℤ} {i : T.Slot} {v : Word β}
    (inside : arrival t p < w.length) (hit : Stored T w t p i v) :
    Tracked T (allSlots T) w (frame t p) (line T w t p i) := by
  induction t using Nat.strong_induction_on generalizing p i v with
  | ind t ih =>
    refine .step ⟨t,p,i,rfl,rfl,rfl⟩ ?_
    intro _ x link
    obtain ⟨_,ref,_⟩ := progress T inside hit
    rw [link,Option.elim_some] at ref
    obtain ⟨s,q,j,lt,le,gap,eq,prev⟩ := ref
    rw [← eq,show frame t p - (x.1.val+1) = frame s q by omega]
    exact ih s lt (le.trans_lt inside) prev

omit [Alphabet α] in
private theorem comp_prefix {X : Type} (M : CArtTransducer α X)
    (pre : u <+: w) {t : ℕ} {p : ℤ} (le : frame t p < u.length) :
    M.comp w t p = M.comp u t p := by
  obtain ⟨s,rfl⟩ := pre
  apply congrArg M.project
  apply nextt_locality
  intro j hj
  apply congrArg M.embed
  unfold frame at le
  rw [word_to_config_apply,word_to_config_apply]
  simp only [List.length_append]
  split_ifs <;> first | rfl | omega | rw [List.getElem_append_left (by omega)]

theorem shown_prefix (pre : u <+: w) (le : r < u.length) :
    Shown T C w r h ↔ Shown T C u r h := by
  constructor
  · rintro ⟨t,p,i,eq,on,read⟩
    rw [comp_prefix C pre (eq.trans_lt le)] at on
    rw [same T pre (eq.trans_lt le)] at read
    exact ⟨t,p,i,eq,on,read⟩
  · rintro ⟨t,p,i,eq,on,read⟩
    exact ⟨t,p,i,eq,by rwa [comp_prefix C pre (eq.trans_lt le)],by rwa [same T pre (eq.trans_lt le)]⟩

/-- Before the hit, including at an arbitrary unaligned cut, no search
through older frames is needed. After it, we can only promise the hit itself. -/
theorem Tracked.cut (path : Tracked T C w r h) (zero : h 0 = blank T)
    (pre : u <+: w) :
    (∀ j ≤ u.length, h j = blank T) ∨
    ∃ s < u.length, (s = r ∨ u.length ≤ s+2) ∧
      ∃ g, Shown T C u s g ∧ ∀ j ≤ u.length, h j = g j := by
  induction path with
  | @step r a on prev ih =>
    by_cases before : r < u.length
    · exact .inr ⟨r,before,.inl rfl,_,(shown_prefix pre before).mp on,fun _ _ => rfl⟩
    by_cases empty : u.length = 0
    · exact .inl fun j le => (show j = 0 by omega) ▸ zero
    have old (j : ℕ) (hj : j ≤ u.length) :
        write T r a j = a.1.elim (blank T) (fun x => x.2 j) := by
      rw [write,ite_eq_right (by simp;omega)]
    cases e : a.1 with
    | none => exact .inl fun j le => by rw [old j le,e];rfl
    | some x =>
      have read (j : ℕ) (hj : j ≤ u.length) : write T r a j = x.2 j := by
        rw [old j hj,e];rfl
      rcases ih (by omega) x e ((read 0 (Nat.zero_le _)).symm.trans zero) with
        silent|⟨k,lt,near,g,on,ok⟩
      · exact .inl fun j le => (read j le).trans (silent j le)
      exact .inr ⟨k,lt,.inr (by omega),g,on,fun j le => (read j le).trans (ok j le)⟩

variable (α) in
private def lastFrames (L : ℕ) : FiniteStateTransducer α Bool where
  Q := Fin (L+4)
  q0 := 0
  δ q _ := ⟨min (q.val+1) (L+3),by omega⟩
  f q := decide (q.val ≤ L+2)

private theorem enabled (L : ℕ) (w : Word α) (r : ℕ) :
    ((lastFrames α L).advice w)[r]? = some true ↔ r < w.length ∧ w.length ≤ r+L+2 := by
  have count (v : Word α) :
      ((lastFrames α L).scanr_reduce v).val = min v.length (L+3) := by
    induction v with
    | nil => simp [lastFrames]
    | cons a v ih =>
      rw [scanr_reduce_cons,List.length_cons]
      change min (((lastFrames α L).scanr_reduce v).val+1) (L+3) = _
      rw [ih];omega
  by_cases lt : r < w.length
  · rw [List.getElem?_eq_getElem (by simpa using lt),Option.some.injEq]
    have eq := scanr_get'_eq2 (M := lastFrames α L) w ⟨r,lt⟩
    change ((lastFrames α L).scanr w)[r]'(by simpa) = true ↔ _
    rw [show ((lastFrames α L).scanr w)[r]'(by simpa) = _ from eq]
    change decide (((lastFrames α L).scanr_reduce (w.drop r)).val ≤ L+2) = true ↔ _
    rw [decide_eq_true_eq,count,List.length_drop]
    omega
  rw [List.getElem?_eq_none (by simp;omega)]
  simp [lt]

theorem LateCover.chunkedAt {L : ℕ} (cover : LateCover T C A L) (few : Narrow T C)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) :
    A.IsChunkedAt (2*budget T) := by
  classical
  let G := (lastFrames α L).advice
  have caught : Catches T C G A := by
    intro w ne
    obtain ⟨t,p,i,inside,hit,late,path⟩ := cover w ne
    refine ⟨t,p,i,inside,hit,fun u pre => ?_⟩
    have stored : Stored T w t p i (A w) := ⟨_,hit,by omega⟩
    rcases path.cut ((spells T inside stored).1 0 (.inl rfl)) pre with silent|⟨s,lt,near,g,on,ok⟩
    · exact ⟨_,.inl rfl,silent⟩
    have := pre.length_le
    exact ⟨g,.inr ⟨s,(enabled L u s).mpr ⟨lt,by omega⟩,on⟩,ok⟩
  refine caught.width (Fractional.scanAsTwoStage _).rt_closed ?_ graph
  obtain ⟨I,fin,bank,enum⟩ := few
  let empty : Line T := fun _ => blank T
  let candidate := fun (w : Word α) (z : Fin (L+2) × I) => bank w (w.length-(z.1.val+1)) z.2
  let offer := fun w z => if Offered T C G w (candidate w z) then candidate w z else empty
  refine ⟨Option (Fin (L+2) × I),inferInstance,fun w a => a.elim empty (offer w),fun w g => ?_⟩
  constructor
  · rintro (rfl|⟨s,active,on⟩)
    · exact ⟨none,rfl⟩
    obtain ⟨lt,near⟩ := (enabled L w s).mp active
    obtain ⟨i,eq⟩ := enum w s lt g on
    let z : Fin (L+2) × I := (⟨w.length-s-1,by omega⟩,i)
    have same : candidate w z = g := by
      unfold candidate
      rwa [show w.length-(z.1.val+1) = s by unfold z;dsimp;omega]
    refine ⟨some z,?_⟩
    change offer w z = g
    unfold offer
    rw [same,ite_eq_left (show Offered T C G w g from .inr ⟨s,active,on⟩)]
  · rintro ⟨_|z,rfl⟩
    · exact .inl rfl
    change Offered T C G w (offer w z)
    unfold offer
    split
    · assumption
    exact .inl rfl

variable (T) in
private def central : Selector T :=
  (tags T).map_project fun z i => (z i).isSome

omit [Alphabet β] in
private theorem central_at {t : ℕ} {p : ℤ} (i : T.Slot) (le : frame t p < w.length) :
    (central T).comp w t p i = true ↔ p = 0 ∨ (t = 0 ∧ 0 ≤ p) := by
  have inside : arrival t p < (w ++ [(default : α)]).length := by
    have := frame_bounds t p
    simp;omega
  have same := comp_prefix (tags T) (List.prefix_append w [default]) le
  rw [central,comp_of_map_project,← same,tag_at T _ _ _ i inside]
  split <;> simp_all [home]

private theorem narrow_central (T : Table (Option α) (Option β)) : Narrow T (central T) := by
  refine ⟨Bool × T.Slot,inferInstance,fun w r z =>
    if z.1 then line T w r 0 z.2 else line T w 0 r z.2,?_⟩
  rintro w r le _ ⟨t,p,i,eq,on,rfl⟩
  rcases (central_at i (eq.trans_lt le)).mp on with rfl|⟨rfl,pos⟩
  · refine ⟨(true,i),?_⟩
    simp [← eq,frame]
  refine ⟨(false,i),?_⟩
  simp [show (r:ℤ) = p by unfold frame at eq;omega]

private theorem tracked_central {P : T.Slot → Prop} (tracks : T.Tracks P)
    (t : ℕ) (lt : t < w.length) (i : T.Slot) (active : P i) :
    Tracked T (central T) w (frame t 0) (line T w t 0 i) := by
  induction t generalizing i with
  | zero =>
    exact .step ⟨0,0,i,rfl,(central_at i (by simpa [frame])).mpr (.inl rfl),rfl⟩
      (by simp [frame])
  | succ t ih =>
    refine .step ⟨t+1,0,i,rfl,(central_at i (by simpa [frame])).mpr (.inl rfl),rfl⟩ ?_
    intro _ x link
    unfold command at link
    rw [data] at link
    obtain ⟨j,ok,rfl⟩ := update_center T tracks active _ _ link
    simpa [line,command,frame,Motion.move] using ih (by omega) j ok

theorem chunked_iff_narrow :
    A.IsChunked ↔ A.graph_language ∈ ℒ (CA_rt (α × β)) ∧
      ∃ (T : Table (Option α) (Option β)) (C : Selector T) (L : ℕ),
        Narrow T C ∧ LateCover T C A L := by
  constructor
  · intro chunk
    obtain ⟨U,P,i,tracks,ok,all⟩ := centered_root chunk
    refine ⟨A.graph_language_in_ca_rt chunk.uniform.toRtClosed,U,central U,0,narrow_central U,?_⟩
    intro w ne
    have lt := Nat.sub_lt (List.length_pos_of_ne_nil ne) Nat.one_pos
    exact ⟨w.length-1,0,i,by simpa [arrival] using lt,all w ne,by simp [frame];omega,
      tracked_central tracks _ lt i ok⟩
  · rintro ⟨graph,_,_,_,few,cover⟩
    exact (cover.chunkedAt few graph).chunked

/-- The chain and its two-frame cut do not require a compiler with a
distinguished output site. The hit need not be late or the frame narrow. -/
theorem of_uniform (uniform : A.IsUniformlyLocallySimulatable) :
    ∃ T : Table (Option α) (Option β), ∀ w, w ≠ [] → ∃ t p i,
      arrival t p < w.length ∧ ((T.run w t p).2 i).close = root (A w) ∧
      Tracked T (allSlots T) w (frame t p) (line T w t p i) := by
  obtain ⟨T,cover⟩ := uniform.cover
  refine ⟨T,fun w ne => ?_⟩
  obtain ⟨t,p,inside,i,hit⟩ := cover w ne
  exact ⟨t,p,i,inside,hit,tracked inside ⟨_,hit,by omega⟩⟩

end CellularAutomata.UniformLocal.Diagonal.History
