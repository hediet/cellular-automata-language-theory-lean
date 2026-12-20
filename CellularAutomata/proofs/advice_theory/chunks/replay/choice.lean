import CellularAutomata.proofs.advice_theory.chunks.converse
import CellularAutomata.proofs.advice_theory.chunks.replay.registers

/-!
# Choosing a link using only prefix tests

The table compares the independent predictions and every bounded extension
of every linked register. In this order the meet condition can be tested
against just the extensions: their set is itself closed under meets.
-/

namespace CellularAutomata.Chunks.Replay

open Advice.MenuLinks

abbrev Linked (J : Type) := (J × Bool) × (J × Bool)
abbrev Offer (J β : Type) (c : ℕ) := Linked J × Piece β c
abbrev Bank (J β : Type) (c : ℕ) := J ⊕ Offer J β c

variable {α β J : Type} {c : ℕ}

def extend (c : ℕ) (u : Linked J → Word β) (e : Offer J β c) := u e.1 ++ e.2.val

def candidates (c : ℕ) (raw : J → Word β) (u : Linked J → Word β) :
    Bank J β c → Word β := Sum.elim raw (extend c u)

private theorem reach_iff {u : Linked J → Word β} {x : Word β} :
    Reach c u x ↔ ∃ e, extend c u e = x := by
  constructor
  · rintro ⟨i,⟨z,rfl⟩,le⟩
    rw [List.length_append] at le
    exact ⟨(i,⟨z,by omega⟩),rfl⟩
  rintro ⟨⟨i,z⟩,rfl⟩
  exact ⟨i,List.prefix_append ..,by simpa [extend] using z.property⟩

private def Fits (r : Bank J β c → Bank J β c → Bool) (d : Move (Linked J) β c) :=
  let atSlot : Linked J → Bank J β c := fun i => Sum.inr (d i)
  (∀ i j, ∃ k, ∀ e, r (.inr e) (atSlot k) = true ↔
    r (.inr e) (atSlot i) = true ∧ r (.inr e) (atSlot j) = true) ∧
  ∀ j e, (r (.inl j) (.inr e) = true →
    ∃ i, r (.inl j) (atSlot i) = true ∧ r (atSlot i) (.inr e) = true) ∧
    (r (.inr e) (.inl j) = true →
    ∃ i, r (.inr e) (atSlot i) = true ∧ r (atSlot i) (.inl j) = true)

variable [Alphabet J] [Alphabet β]

attribute [local instance] pieceAlphabet

noncomputable def pick (r : Bank J β c → Bank J β c → Bool) : Move (Linked J) β c :=
  Classical.epsilon (Fits r)

variable {u : Linked J → Word β} {raw : J → Word β}

omit [Alphabet J] in
private theorem attainable (closed : ∀ i j, ∃ k, u k = fork (u i) (u j))
    (i : Linked J) (raw : J → Word β) (c : ℕ) :
    ∃ d, Fits (compare (candidates c raw u)) d := by
  obtain ⟨v,forks,cover,grow⟩ := brackets raw u i closed c
  choose d eq using fun l => reach_iff.mp (grow l)
  refine ⟨d,?_⟩
  simp only [Fits,compare,candidates,Sum.elim_inl,Sum.elim_inr,decide_eq_true_eq,eq]
  constructor
  · intro l m
    obtain ⟨k,hk⟩ := forks l m
    exact ⟨k,fun e => by rw [hk,prefix_fork]⟩
  intro j e
  have h := reach_iff.mpr (show ∃ z, extend c u z = extend c u e from ⟨e,rfl⟩)
  constructor
  · intro le
    obtain ⟨k,sub,len⟩ := cover j _ le _ h List.prefix_rfl
    exact ⟨k,List.prefix_of_prefix_length_le le sub (by have := le.length_le;omega),sub⟩
  · intro le
    obtain ⟨k,sub,len⟩ := cover j _ List.prefix_rfl _ h le
    exact ⟨k,List.prefix_of_prefix_length_le le sub (by have := le.length_le;omega),sub⟩

def Predicts (A : Advice α β) (c : ℕ) (w : Word α) (raw : J → Word β) :=
  (∃ j, raw j = []) ∧ ∀ s, ∃ j, raw j <+: A (w ++ s) ∧ w.length - c*s.length ≤ (raw j).length

theorem pick_ready {A : Advice α β} {p : Word α} {a : α}
    (prev : Ready A c p u) (pred : Predicts A c (p ++ [a]) raw) :
    Ready A c (p ++ [a]) (update u (pick (compare (candidates c raw u)))) := by
  let d := pick (compare (candidates c raw u))
  let v := update u d
  have rule : Fits (compare (candidates c raw u)) d :=
    Classical.epsilon_spec (attainable prev.2.1 default raw c)
  simp only [Fits,compare,candidates,Sum.elim_inl,Sum.elim_inr,decide_eq_true_eq] at rule
  have grow (i) : Reach c u (v i) := reach_iff.mpr ⟨d i,rfl⟩
  have between (j : J) (x : Word β) (hx : Reach c u x) :
      (raw j <+: x → ∃ i, raw j <+: v i ∧ v i <+: x) ∧
      (x <+: raw j → ∃ i, x <+: v i ∧ v i <+: raw j) := by
    obtain ⟨e,rfl⟩ := reach_iff.mp hx
    exact rule.2 j e
  change Ready A c (p ++ [a]) v
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := prev.1
    obtain ⟨j,hj⟩ := pred.1
    have hz : Reach c u [] := ⟨i,by rw [hi],by simp⟩
    obtain ⟨l,_,sub⟩ := (between j [] hz).1 (by rw [hj])
    exact ⟨l,sub.eq_of_length_le (Nat.zero_le _)⟩
  · intro i j
    obtain ⟨k,hk⟩ := rule.1 i j
    have meet (x) (hx : Reach c u x) : x <+: v k ↔ x <+: v i ∧ x <+: v j := by
      obtain ⟨e,rfl⟩ := reach_iff.mp hx
      exact hk e
    exact ⟨k,antisymm_of List.IsPrefix
      (prefix_fork.mpr ((meet _ (grow k)).mp List.prefix_rfl))
      ((meet _ (reach_closed prev.2.1 (grow i) (grow j))).mpr (sides ..))⟩
  intro s
  obtain ⟨i,old,wide⟩ := Hits.prev p a u prev.2 s
  obtain ⟨j,sub,len⟩ := pred.2 s
  let y := A (p ++ [a] ++ s)
  let x := y.take ((u i).length + (c+1))
  have hx : Reach c u x := ⟨i,UniformLocal.prefix_of_shorter old _ (by omega),by simp [x]⟩
  have xy : x <+: y := List.take_prefix ..
  rcases List.prefix_or_prefix_of_prefix sub xy with le|le
  · obtain ⟨k,lo,hi⟩ := (between j x hx).1 le
    exact ⟨k,hi.trans xy,len.trans lo.length_le⟩
  obtain ⟨k,lo,hi⟩ := (between j x hx).2 le
  refine ⟨k,hi.trans sub,le_trans ?_ lo.length_le⟩
  rw [show x.length = min ((u i).length + (c+1)) y.length from List.length_take]
  exact le_min wide (len.trans sub.length_le)

end CellularAutomata.Chunks.Replay
