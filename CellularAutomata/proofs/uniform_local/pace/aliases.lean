import CellularAutomata.proofs.uniform_local.pace.fibers

/-!
# Conflicts at every link, with just one answer

Replace slot `i` by four aliases `(i,a,b)`. Expose `a` in its name,
but use `(j,b,b)` for each incoming register `j`. Changing the hidden
bit therefore changes the answer to **every** link. Erasing both bits
recovers an ordinary centered log with zero charge at its readout.

This separates the two tests on the same named compiler log, not the
advice classes obtained by existentially choosing the compiler.
-/

namespace CellularAutomata.UniformLocal.Diagonal

open CellAutomaton
open UnitRate (row at_dir run_step)

variable {α β X : Type} {k n b : ℕ} {x : X} {v : Word β}

theorem Path.length_of_conflicts [Alphabet β] [Alphabet X] {f : ℕ → Page k β X} (path : Path f n x v b)
    (paid : ∀ r < n, ∀ i a, a ∈ offer (f r) i → a.1 ≠ none → conflict (f r) i = 1) :
    v.length ≤ (b+1)*(2*k+1) := by
  induction path with
  | @stop m x z here =>
    exact (length_unpack z).trans (Nat.le_mul_of_pos_left _ (by omega))
  | @link m x z d y u b here prev ih =>
    rw [List.length_append,paid _ (by omega) _ _ here (by simp),Nat.succ_mul (b+1)]
    exact Nat.add_le_add (ih (fun r lt => paid r (by omega))) (length_unpack z)

namespace Aliases

variable (T : Table (Option α) (Option β))

private abbrev Slot := T.Slot × Bool × Bool

private def pin (j : Fin 3 × T.Slot) (b : Bool) :
    Term (Option β ⊕ Fin 3 × Slot T) := .leaf (.inr (j.1,j.2,b,b))

private abbrev copy : Table (Option α) (Option β) where
  Control := T.Control
  Slot := Slot T
  start a := ((T.start a).1,fun i => (T.start a).2 i.1)
  step d := ((T.step d).1,fun i => ((T.step d).2 i.1).fill (fun j => pin T j i.2.2))
  read d := (T.read d).fill (fun i => .leaf (.inr (i,false,false)))

private theorem tracks {P : T.Slot → Prop} (h : T.Tracks P) :
    (copy T).Tracks (fun i => P i.1) :=
  ⟨fun d => Term.follows_fill (h.read d) (fun _ ok => ok),
    fun d i live => Term.follows_fill (h.step d i.1 live) (fun _ ok => ok)⟩

variable (w : Word α)

private theorem run (t : ℕ) (p : ℤ) :
    ((copy T).run w t p).1 = (T.run w t p).1 ∧
    ∀ i : Slot T, ((copy T).run w t p).2 i = (T.run w t p).2 i.1 := by
  induction t generalizing p with
  | zero => exact ⟨rfl,fun i => rfl⟩
  | succ t ih =>
    have eq : (fun d => (row (copy T) w t p d).1) = fun d => (row T w t p d).1 := by
      funext d;rw [at_dir,at_dir];exact (ih _).1
    refine ⟨congrArg (fun d => (T.step d).1) eq,fun i => ?_⟩
    rw [run_step,run_step,eq]
    let u := (T.step (fun d => (row T w t p d).1)).2 i.1
    change (u.fill (fun j => pin T j i.2.2)).fill _ = u.fill _
    rw [Term.fill_twice]
    apply congrArg (fun f => u.fill f)
    funext j
    change (row (copy T) w t p j.1).2 (j.2,i.2.2,i.2.2) = (row T w t p j.1).2 j.2
    rw [at_dir,at_dir]
    exact (ih _).2 _

private abbrev Key := Option (Bool × T.Slot) × Bool

private def names : CArtTransducer α (Slot T → Key T) :=
  (tags T).map_project (fun z i => (z i.1,i.2.1))

private def slot (f : Bool → Bool) (i : Slot T) : Slot T := (i.1,f i.2.1,f i.2.2)

private theorem tick (f : Bool → Bool) (d : Fin 3 → T.Control) (i : Slot T) :
    ((copy T).step d).2 (slot T f i) =
      (((copy T).step d).2 i).fill (fun j => .leaf (.inr (j.1,slot T f j.2))) := by
  let u := (T.step d).2 i.1
  change u.fill _ = (u.fill _).fill _
  induction u with
  | leaf a => cases a <;> rfl
  | node l m r hl hm hr => rw [Term.fill,Term.fill,Term.fill,hl,hm,hr]

private def erase (x : Key T) : Option (Bool × Slot T) :=
  x.1.map (fun z => (z.1,z.2,false,false))

private def flip (x : Key T) : Key T := (x.1,!x.2)

variable [Alphabet α] [Alphabet β]

set_option synthInstance.maxSize 1024

private theorem projects {n : ℕ} {x : Key T} (le : n ≤ w.length)
    (h : Spells (log (copy T) (names T) w) n x v) :
    Spells (log (copy T) (tags (copy T)) w) n (erase T x) v := by
  apply h.map (erase T)
  intro r hr y a ha
  obtain ⟨t,p,i,ok,eq,rfl,rfl⟩ := (entry _ _ (hr.trans_le le) _ _).mp ha
  let f := fun _ : Bool => false
  have keys (s : ℕ) (q : ℤ) (j : Slot T) :
      erase T ((names T).comp w s q j) = (tags (copy T)).comp w s q (slot T f j) := by
    change (((tags T).comp w s q j.1).map _) = _
    change (if ((tags T).nextt w s q).2.2 then some _ else none).map _ =
      if ((tags T).nextt w s q).2.2 then some _ else none
    split <;> rfl
  exact (entry _ _ (hr.trans_le le) _ _).mpr ⟨t,p,slot T f i,ok,eq,(keys t p i).symm,
    (reindex (copy T) (names T) w (tags (copy T)) (slot T f) (erase T)
      (fun _ _ => rfl) (tick T f) keys t p i).symm⟩

private theorem paid (r : ℕ) (hr : r < w.length) (x : Key T) (a)
    (ha : a ∈ offer (log (copy T) (names T) w r) x) (link : a.1 ≠ none) :
    conflict (log (copy T) (names T) w r) x = 1 := by
  let g := flip T
  have alt : rename (Prod.map id g) a ∈ offer (log (copy T) (names T) w r) x := by
    obtain ⟨t,p,i,ok,eq,rfl,rfl⟩ := (entry _ _ hr _ _).mp ha
    let j : Slot T := (i.1,i.2.1,!i.2.2)
    have other := reindex (copy T) (names T) w (names T) (slot T not) g
      (fun _ _ => rfl) (tick T not) (fun _ _ _ => rfl) t p i
    refine (entry _ _ hr _ _).mpr ⟨t,p,j,ok,eq,rfl,?_⟩
    rw [other]
    exact same_slot (copy T) (names T) w (i := j) (j := slot T not i)
      (fun _ => rfl) (fun _ => rfl) t p
  have diff : a ≠ rename (Prod.map id g) a := by
    obtain ⟨_|⟨d,z,c⟩,b⟩ := a
    · exact (link rfl).elim
    · cases c <;> simp [rename,g,flip]
  have large := Finset.one_lt_card.mpr ⟨a,ha,_,alt,diff⟩
  exact ite_eq_left large

private theorem few {A : Advice α β} {P : T.Slot → Prop} (track : T.Tracks P)
    {i : T.Slot} (hi : P i)
    (rooted : ∀ v, v ≠ [] → ((T.run v (v.length-1) 0).2 i).close = root (A v)) :
    (copy T).Covers A ∧ Few (copy T) (names T) A 1 := by
  let j : Slot T := (i,false,false)
  have hit (w) (ne : w ≠ []) :
      (((copy T).run w (w.length-1) 0).2 j).close = root (A w) := by
    rw [(run T w _ _).2];exact rooted w ne
  refine ⟨fun w ne => ⟨w.length-1,0,by simp;exact List.length_pos_of_ne_nil ne,j,hit w ne⟩,
    fun w ne => ?_⟩
  have pos := List.length_pos_of_ne_nil ne
  let t := w.length-1
  have live : Stored (copy T) w t 0 j (A w) := ⟨_,hit w ne,by omega⟩
  have inside : Motion.arrival t 0 < w.length := by simp [Motion.arrival,t];omega
  let x := (names T).comp w t 0 j
  have now : Spells (log (copy T) (names T) w) w.length x (A w) := by
    have p := path _ (names T) inside live
    rwa [show frame t 0+1 = w.length by simp [frame,t];omega] at p
  refine ⟨x,true,⟨_,le_rfl,now,fun _ => Script.later_zero _ _ _ _ le_rfl⟩,{A w},by simp,
    fun v hv => ?_⟩
  have q := projects T w le_rfl (Fiber.last _ now hv)
  have clean := centered_path (copy T) w (tracks T track) (i := j) hi (t := t)
    (by omega) live
  have key : erase T x = home (copy T) t j := by
    change erase T ((tags T).comp w t 0 i,false) = _
    rw [tag_at T w _ _ _ inside,ite_eq_left (Or.inl rfl)]
    rfl
  rw [key] at q
  rw [show t+1 = w.length by omega] at clean
  exact Finset.mem_singleton.mpr (Fiber.unique _ clean rfl q).symm

end Aliases

open Aliases in
theorem unbounded_conflicts [Alphabet α] [Alphabet β] {A : Advice α β} (h : A.IsChunked) :
    ∃ (T : Table (Option α) (Option β)) (Y : Type) (_ : Alphabet Y)
      (C : CArtTransducer α (T.Slot → Y)), T.Covers A ∧ Few T C A 1 ∧ ¬Bounded T C A := by
  obtain ⟨T,P,i,track,hi,full⟩ := centered_root h
  obtain ⟨cover,one⟩ := few T track hi full
  refine ⟨_,_,inferInstance,_,cover,one,?_⟩
  rintro ⟨_,K,all⟩
  let w := List.replicate ((K+1)*(2*budget (copy T)+1)+1) (default : α)
  obtain ⟨n,le,x,b,route,cost,_⟩ := all w (by simp [w])
  have lit := route.length_of_conflicts fun r lt => paid T w r (lt.trans_le le)
  rw [advice_len] at lit
  have size := lit.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ cost))
  unfold w at size
  rw [List.length_replicate] at size
  exact Nat.not_succ_le_self _ size

end CellularAutomata.UniformLocal.Diagonal
