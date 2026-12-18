import CellularAutomata.proofs.uniform_local.pace.values
import CellularAutomata.proofs.uniform_local.pace.center

/-!
# Distinct outputs of an arrival log

One finite tape relation handles both arbitrary starting frames and the
last offer of a given name. It reads frames in increasing order. A link
of length two goes through a delayed state and emits nothing there.
No restriction is made on how often a path may encounter a conflict.
-/

namespace CellularAutomata.UniformLocal.Diagonal

open Readers

variable {α β X : Type} [Alphabet β] [Alphabet X] {k : ℕ}

set_option synthInstance.maxSize 1024

def Spells (f : ℕ → Page k β X) (n : ℕ) (x : X) (v : Word β) :=
  ∃ b, Path f n x v b

def Fiber (f : ℕ → Page k β X) (n : ℕ) (x : X) (latest : Bool) (v : Word β) :=
  ∃ m ≤ n, Spells f m x v ∧ (latest = true → later f x m n = 0)

theorem Spells.map {Y : Type} [Alphabet Y] {f : ℕ → Page k β X} {g : ℕ → Page k β Y}
    {n : ℕ} {x : X} {v : Word β} (h : Spells f n x v) (φ : X → Y)
    (push : ∀ r < n, ∀ i a, a ∈ offer (f r) i → rename (Prod.map id φ) a ∈ offer (g r) (φ i)) :
    Spells g n (φ x) v := by
  obtain ⟨b,p⟩ := h
  induction p with
  | stop here => exact ⟨_,.stop (push _ (by omega) _ _ here)⟩
  | @link m x z d y u b here prev ih =>
    obtain ⟨c,q⟩ := ih (fun r lt => push r (by omega))
    exact ⟨_,.link (d := d) (push _ (by omega) _ _ here) q⟩

namespace Fiber

private inductive Pos (X : Type) where
  | blank
  | now (x : X)
  | delay (x : X)
  | result (x : X) (latest : Bool)
  deriving DecidableEq, Fintype, Inhabited

private def parent (a : Command k β X) : Pos X :=
  a.1.elim .blank (fun j => if j.1 = 0 then .now j.2 else .delay j.2)

private abbrev pass (e : Page k β X) (x : X) (l : Bool) :=
  l = true → ¬(offer e x).Nonempty

private def machine (k : ℕ) (β X : Type) [Alphabet β] [Alphabet X] :
    Net (Page k β X) (Pos X) (Option (Command k β X)) β where
  first
    | .blank => true
    | _ => false
  on e
    | .blank,none | .delay _,none => true
    | .result x l,none => decide (pass e x l)
    | .now x,some a | .result x _,some a => decide (a ∈ offer e x)
    | _,_ => false
  parent _ s
    | some a => parent a
    | none => match s with
      | .delay x => .now x
      | _ => s
  emit _ _ c := c.elim [] (fun a => unpack a.2)

variable (f : ℕ → Page k β X)

private def atState (n : ℕ) (s : Pos X) (v : Word β) : Prop :=
  match s with
  | .blank => v = []
  | .now x => Spells f n x v
  | .delay x => Spells f (n-1) x v
  | .result x l => Fiber f n x l v

private theorem zero (x : X) (v : Word β) : ¬Spells f 0 x v := by
  rintro ⟨_,path⟩
  cases path

private theorem spells (n : ℕ) (x : X) (v : Word β) :
    Spells f (n+1) x v ↔
      ∃ a ∈ offer (f n) x, ∃ u, atState f n (parent a) u ∧ u ++ unpack a.2 = v := by
  constructor
  · rintro ⟨_,path⟩
    cases path with
    | stop here => exact ⟨_,here,[],rfl,rfl⟩
    | @link m x z d y u b here prev =>
      refine ⟨_,here,u,?_,rfl⟩
      fin_cases d <;> exact ⟨b,prev⟩
  · rintro ⟨⟨_|⟨d,y⟩,z⟩,here,u,prev,rfl⟩
    · change u = [] at prev
      subst u
      exact ⟨_,.stop here⟩
    · fin_cases d
      · change Spells f n y u at prev
        cases n with
        | zero => exact (zero f y u prev).elim
        | succ n =>
          obtain ⟨b,h⟩ := prev
          exact ⟨_,Path.link (d := 0) here h⟩
      · change Spells f (n-1) y u at prev
        obtain _|(_|n) := n
        · exact (zero f y u prev).elim
        · exact (zero f y u prev).elim
        obtain ⟨b,h⟩ := prev
        exact ⟨_,Path.link (d := 1) here h⟩

private theorem result (n : ℕ) (x : X) (l : Bool) (v : Word β) :
    Fiber f (n+1) x l v ↔ (pass (f n) x l ∧ Fiber f n x l v) ∨ Spells f (n+1) x v := by
  constructor
  · rintro ⟨m,le,read,endAt⟩
    rcases eq_or_lt_of_le le with rfl|lt
    · exact .inr read
    have small := Nat.le_of_lt_succ lt
    refine .inl ⟨fun yes on => ?_,m,small,read,fun yes => ?_⟩
    · have := endAt yes
      simp [later,small,on] at this
    · have := endAt yes
      rw [later] at this
      omega
  · rintro (⟨off,m,le,read,last⟩|here)
    · exact ⟨m,by omega,read,fun yes => by simp [later,last yes,off yes]⟩
    · exact ⟨n+1,le_rfl,here,fun _ => Script.later_zero _ _ _ _ le_rfl⟩

private theorem run (n : ℕ) (s : Pos X) (v : Word β) :
    v ∈ (machine k β X).values ((List.range n).map f) s ↔ atState f n s v := by
  induction n generalizing s v with
  | zero =>
    rw [List.range_zero,List.map_nil,Net.start]
    cases s <;> simp [machine,atState,Fiber,zero]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,Net.next,Net.step_mem]
    simp only [ih]
    cases s with
    | blank => simp [machine,Option.exists,atState]
    | delay x => simp [machine,Option.exists,atState]
    | now x =>
      rw [atState,spells]
      simp only [machine,Option.exists,Option.elim_some,decide_eq_true_eq,Bool.false_eq_true,
        false_and,false_or]
    | result x l =>
      rw [atState,result,spells]
      simp only [machine,Option.exists,Option.elim_none,Option.elim_some,decide_eq_true_eq,
        List.append_nil,exists_eq_right,atState]

theorem finite (n : ℕ) (x : X) (l : Bool) :
    ∃ s : Finset (Word β), ∀ v, v ∈ s ↔ Fiber f n x l v :=
  ⟨_,run f n (.result x l)⟩

private theorem only {e : Page k β X} {x : X} {a c : Command k β X}
    (zero : conflict e x = 0) (ha : a ∈ offer e x) (hc : c ∈ offer e x) : a = c :=
  Finset.card_le_one.mp (by unfold conflict at zero;split at zero <;> omega) a ha c hc

theorem unique {n : ℕ} {x : X} {v : Word β} {b : ℕ}
    (path : Path f n x v b) (free : b = 0) {u : Word β} (other : Spells f n x u) : v = u := by
  induction path generalizing u with
  | stop here =>
    obtain ⟨a,ha,u,prev,rfl⟩ := (spells f _ _ _).mp other
    cases only free here ha
    change u = [] at prev
    rw [prev,List.nil_append]
  | @link m x z d y v b here prev ih =>
    obtain ⟨a,ha,u,old,rfl⟩ := (spells f _ _ _).mp other
    cases only (by omega) here ha
    have valid : Spells f (m+1) y u := by fin_cases d <;> exact old
    rw [ih (by omega) valid]

private theorem earlier {m n : ℕ} {x : X} (off : later f x m n = 0)
    {r : ℕ} {u : Word β} (le : r ≤ n) (other : Spells f r x u) : r ≤ m := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [later] at off
    rcases eq_or_lt_of_le le with rfl|lt
    · obtain ⟨a,ha,_⟩ := (spells f _ _ _).mp other
      by_contra! small
      simp [Nat.le_of_lt_succ small,show (offer (f n) x).Nonempty from ⟨a,ha⟩] at off
    · exact ih (by omega) (by omega) other

theorem last {n : ℕ} {x : X} {u v : Word β} (now : Spells f n x u)
    (h : Fiber f n x true v) : Spells f n x v := by
  obtain ⟨m,le,read,last⟩ := h
  rwa [Nat.le_antisymm (earlier f (last rfl) le_rfl now) le]

theorem singleton {n : ℕ} {v : Word β} (free : Reads f n v 0) :
    ∃ x, ∀ u, Fiber f n x true u ↔ u = v := by
  obtain ⟨m,le,x,b,path,zero,last⟩ := free
  refine ⟨x,fun u => ⟨?_,?_⟩⟩
  · rintro ⟨r,small,read,off⟩
    have eq := Nat.le_antisymm (earlier f (Nat.eq_zero_of_le_zero last) small read)
      (earlier f (off rfl) le ⟨b,path⟩)
    subst r
    exact (unique f path (Nat.eq_zero_of_le_zero zero) read).symm
  · rintro rfl
    exact ⟨m,le,⟨b,path⟩,fun _ => Nat.eq_zero_of_le_zero last⟩

variable [Alphabet α]

theorem chunked {A : Advice α β} (graph : A.graph_language ∈ ℒ (CA_rt (α × β)))
    {D : Advice α (Page k β X)} (two : Nonempty D.IsTwoStageAdvice)
    (feed : Word α → ℕ → Page k β X) (eq : ∀ w, D w = (List.range w.length).map (feed w))
    (K : ℕ) (hit : ∀ w, w ≠ [] → ∃ x l, Fiber (feed w) w.length x l (A w) ∧
      ∃ s : Finset (Word β), s.card ≤ K ∧ ∀ v, Fiber (feed w) w.length x l v → v ∈ s) :
    A.IsChunked := by
  apply (machine k β X).chunked K graph two
  intro w ne
  obtain ⟨x,l,read,s,size,all⟩ := hit w ne
  rw [eq]
  have h := run (feed w) w.length (.result x l)
  exact ⟨_,(h _).mpr read,(Finset.card_le_card (fun v hv => all v ((h _).mp hv))).trans size⟩

end Fiber

variable [Alphabet α] {A : Advice α β}

def Few (T : Table (Option α) (Option β)) (C : CArtTransducer α (T.Slot → X))
    (A : Advice α β) (K : ℕ) : Prop :=
  ∀ w, w ≠ [] → ∃ x l, Fiber (log T C w) w.length x l (A w) ∧
    ∃ s : Finset (Word β), s.card ≤ K ∧ ∀ v, Fiber (log T C w) w.length x l v → v ∈ s

theorem Few.chunked {T : Table (Option α) (Option β)} {C : CArtTransducer α (T.Slot → X)}
    {K : ℕ} (h : Few T C A K) (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunked := by
  obtain ⟨D,two,eq⟩ := log_two T C
  exact Fiber.chunked graph two _ eq _ h

theorem chunked_iff_few :
    A.IsChunked ↔ A.graph_language ∈ ℒ (CA_rt (α × β)) ∧
      ∃ T : Table (Option α) (Option β), T.Covers A ∧
        ∃ (Y : Type) (_ : Alphabet Y) (N : CArtTransducer α (T.Slot → Y)) (K : ℕ), Few T N A K := by
  constructor
  · intro h
    obtain ⟨T,cover,Y,fin,N,clean⟩ := centered h
    have uniform := (Fractional.restartable_iff_chunked.mpr h).uniform
    refine ⟨A.graph_language_in_ca_rt uniform.toRtClosed,T,cover,Y,fin,N,1,fun w ne => ?_⟩
    obtain ⟨x,eq⟩ := Fiber.singleton _ (clean w ne)
    exact ⟨x,true,(eq _).mpr rfl,{A w},by simp,fun v hv => Finset.mem_singleton.mpr
      ((eq v).mp hv)⟩
  · rintro ⟨graph,_,_,_,_,_,_,few⟩
    exact few.chunked graph

end CellularAutomata.UniformLocal.Diagonal
