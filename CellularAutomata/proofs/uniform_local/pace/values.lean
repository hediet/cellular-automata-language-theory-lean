import CellularAutomata.proofs.uniform_local.pace.branch

/-!
# Finite *values* suffice, not finite ambiguity

At level `K` retain a subset containing at least `K` distinct outputs,
or all outputs if there are fewer. To pass to `K+1`, an incoming edge
from a state already having `K+1` outputs carries that whole bank:
appending a fixed word is injective. Without such an edge, level `K`
is exact on every predecessor. Extending that lower bank therefore
gives the full union, whose size we can test online.

Only the final state used for a given input needs a bound. All other
states and all other tapes may have arbitrarily many distinct outputs.
-/

namespace CellularAutomata.UniformLocal.Readers.Net

open Chunks

variable {X I E β : Type} [Alphabet E] [Alphabet β] {N : Net X I E β}
  {B : Bank X I β} {K : ℕ}

def Enough (N : Net X I E β) (K : ℕ) (B : Bank X I β) :=
  ∀ w i, B.out w i ⊆ N.values w i ∧ (B.out w i = N.values w i ∨ K ≤ (B.out w i).card)

theorem Enough.small (h : N.Enough K B) {w : Word X} {i : I}
    (few : (N.values w i).card ≤ K) : B.out w i = N.values w i :=
  (h w i).2.elim id (fun big => Finset.eq_of_subset_of_card_le (h w i).1 (few.trans big))

private theorem incoming (N : Net X I E β) (p : Word X) (a : X) (i : I) (e : E)
    (ok : N.on a i e = true) {s : Finset (Word β)} (sub : s ⊆ N.values p (N.parent a i e)) :
    s.image (· ++ N.emit a i e) ⊆ N.values (p ++ [a]) i := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  rw [next]
  exact N.step_mem.mpr ⟨e,ok,u,sub hu,rfl⟩

private theorem append_size (s : Finset (Word β)) (z : Word β) :
    (s.image (· ++ z)).card = s.card :=
  Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_right h)

private theorem merge (h : N.Enough K B) (p : Word X) (a : X) (i : I)
    (few : ∀ e, N.on a i e = true → (N.values p (N.parent a i e)).card ≤ K) :
    N.step (B.out p) a i = N.values (p ++ [a]) i := by
  rw [next]
  ext v
  rw [step_mem,step_mem]
  exact exists_congr fun e => and_congr_right fun on => by rw [h.small (few e on)]

variable (N) (K)

private def rich (w : Word X) (i : I) := decide (K ≤ (N.values w i).card)

private noncomputable def pick (a : X) (flags : I → Bool) (i : I) :=
  if h : ∃ e, N.on a i e = true ∧ flags (N.parent a i e) = true then some h.choose else none

private theorem missing {p : Word X} {a : X} {i : I}
    (no : N.pick a (N.rich (K+1) p) i = none) (e : E) (on : N.on a i e = true) :
    (N.values p (N.parent a i e)).card ≤ K := by
  rw [pick] at no
  split at no
  · contradiction
  next h => exact Nat.le_of_not_gt (fun lt => h ⟨e,on,decide_eq_true lt⟩)

private theorem picked {p : Word X} {a : X} {i : I} {e : E}
    (yes : N.pick a (N.rich K p) i = some e) :
    N.on a i e = true ∧ K ≤ (N.values p (N.parent a i e)).card := by
  rw [pick] at yes
  split at yes
  next h =>
    cases yes
    exact ⟨h.choose_spec.1,of_decide_eq_true h.choose_spec.2⟩
  · contradiction

variable [Alphabet X] [Alphabet I]

private theorem observe (h : N.Enough K B) :
    View (fun p a => N.pick a (N.rich (K+1) p)) := by
  let all := fun (_ : Word X) (_ : X) (_ : I) => (none : Option E)
  have easy : View all := View.letter.map (fun _ => fun _ => none)
  let D := N.branch B all easy
  let step := fun (flags : I → Bool) (data : X × (I → Bool)) (i : I) =>
    (N.pick data.1 flags i).isSome || data.2 i
  have seen := View.letter.pair (D.wide (K+1)) Prod.mk
  have prev : View (fun p _ => N.rich (K+1) p) := by
    apply seen.previous _ step
    intro p a
    funext i
    change decide (K+1 ≤ (N.values (p ++ [a]) i).card) =
      ((N.pick a (N.rich (K+1) p) i).isSome || decide (K+1 ≤ (D.out (p ++ [a]) i).card))
    cases chosen : N.pick a (N.rich (K+1) p) i with
    | none =>
      rw [N.extend B all easy p a i rfl,merge h p a i (N.missing K chosen)]
      rfl
    | some e =>
      obtain ⟨on,many⟩ := N.picked (K+1) chosen
      have size := Finset.card_le_card (N.incoming p a i e on (Finset.Subset.refl _))
      rw [append_size] at size
      simp [many.trans size]
  exact View.letter.pair prev N.pick

private def zero (X I β : Type) [Alphabet X] : Bank X I β where
  P := {
    R := Unit
    cmd := fun _ _ _ => ((),[])
    seen := View.letter.map (fun (_ : X) (_ : Unit) => ((),([] : Word β)))
  }
  Key := Unit
  reg _ _ := ()
  live _ _ _ := false
  seen := View.letter.map (fun (_ : X) (_ : I) (_ : Unit) => false)

theorem bank : ∃ B : Bank X I β, N.Enough K B := by
  induction K with
  | zero =>
    refine ⟨zero X I β,fun w i => ?_⟩
    simp [Bank.out,zero]
  | succ K ih =>
    obtain ⟨B,h⟩ := ih
    let route := fun p a => N.pick a (N.rich (K+1) p)
    have hr : View route := N.observe K h
    let D := N.branch B route hr
    refine ⟨D,fun w => ?_⟩
    induction w using List.reverseRecOn with
    | nil =>
      intro i
      have eq := N.branch_start B route hr i
      exact ⟨eq.subset,Or.inl eq⟩
    | append_singleton p a ih =>
      intro i
      cases chosen : route p a i with
      | none =>
        have eq := (N.extend B route hr p a i chosen).trans
          (merge h p a i (N.missing K chosen))
        exact ⟨eq.subset,Or.inl eq⟩
      | some e =>
        obtain ⟨on,many⟩ := N.picked (K+1) chosen
        have old := ih (N.parent a i e)
        rw [N.carry B route hr p a i e chosen]
        refine ⟨N.incoming p a i e on old.1,Or.inr ?_⟩
        rw [append_size]
        exact old.2.elim (fun eq => by rwa [eq]) id

theorem readers :
    ∃ (R : Type) (_ : Alphabet R) (g : R → Word X → Word β), (∀ r, Guess (g r)) ∧
      ∀ w i, (N.values w i).card ≤ K → ∀ v ∈ N.values w i, ∃ r, g r w = v := by
  obtain ⟨D,h⟩ := N.bank K
  refine ⟨_,inferInstance,fun r w => D.P.val w r,D.P.guess,fun w i few v hv => ?_⟩
  rw [← h.small few] at hv
  obtain ⟨k,_,eq⟩ := D.mem.mp hv
  exact ⟨_,eq⟩

theorem chunked {α : Type} [Alphabet α] {A : Advice α β} {tape : Advice α X}
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) (two : Nonempty tape.IsTwoStageAdvice)
    (hit : ∀ w, w ≠ [] → ∃ i, A w ∈ N.values (tape w) i ∧ (N.values (tape w) i).card ≤ K) :
    A.IsChunked := by
  obtain ⟨R,fin,g,read,all⟩ := N.readers K
  obtain ⟨T,rfl⟩ := two
  apply Fractional.restartable_iff_chunked.mp
  apply of_guesses graph (fun r w => g r (T.advice w))
  · intro r
    obtain ⟨Y,inst,U,f,eq⟩ := read r
    exact ⟨_,_,compose_two_stage U T,f,fun w => by
      rw [compose_two_stage_spec,Function.comp_apply,eq]⟩
  · intro w ne
    obtain ⟨i,h,small⟩ := hit w ne
    exact all _ i small _ h

end CellularAutomata.UniformLocal.Readers.Net
