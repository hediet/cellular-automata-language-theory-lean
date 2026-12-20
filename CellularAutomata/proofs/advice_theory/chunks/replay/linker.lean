import CellularAutomata.proofs.advice_theory.chunks.inverse
import CellularAutomata.proofs.advice_theory.chunks.replay.choice

/-!
# Replaying editable predictions as append-only links

Between two links, copy the prediction rows and perform parallel single
letter edits on them. At a link, expand each old linked row into all its
bounded extensions. One comparison table chooses the new parents and
pieces; one simultaneous copy prepares the next round. All these local
expansions are fixed substitutions on a finite alphabet.
-/

namespace CellularAutomata.Chunks.Replay

open Advice.MenuLinks MenuTests

variable {α β J : Type} {c : ℕ}

abbrev Action (J β : Type) := (J → J) ⊕ (J → Option (Edit β))

def act (u : J → Word β) : Action J β → J → Word β
  | .inl f => u ∘ f
  | .inr g => fun i => (g i).elim (u i) fun e => e.apply (u i)

namespace Linker

private abbrev Micro (J β : Type) (c : ℕ) :=
  Option ((J → J) ⊕ Bank J β c × Edit β)

private abbrev Key (J β : Type) (c : ℕ) := Move (Linked J) β c

private def base (c : ℕ) (raw : J → Word β) (u : Linked J → Word β) :
    Bank J β c → Word β := Sum.elim raw (u ∘ Prod.fst)

variable [Alphabet J] [Alphabet β]

attribute [local instance] pieceAlphabet
set_option synthInstance.maxSize 2048

private noncomputable def machine (J β : Type) [Alphabet J] [Alphabet β] (c : ℕ) :
    Program (Micro J β c) (Bank J β c) β (Key J β c) where
  start := default
  next q a r := match a with
    | some (.inl f) => (q,.copy (Sum.map f id))
    | some (.inr (i,e)) => (q,.edit i e)
    | none => (pick r,.copy (Sum.map id (pick r ∘ Prod.fst)))

private def edits (i : Bank J β c) (l : List (Edit β)) : List (Micro J β c) :=
  l.map fun e => some (.inr (i,e))

private noncomputable def batch (f : Bank J β c → List (Edit β)) :=
  Finset.univ.toList.flatMap fun i => edits i (f i)

private theorem batch_spec (q : Key J β c) (u : Bank J β c → Word β)
    (f : Bank J β c → List (Edit β)) :
    (batch f).foldl (machine J β c).step (q,u) =
      (q,fun i => (f i).foldl (fun x e => e.apply x) (u i)) := by
  let P := machine J β c
  have one (i : Bank J β c) (l : List (Edit β)) (v : Bank J β c → Word β) :
      (edits i l).foldl P.step (q,v) = (q,fun j => if j = i then
        l.foldl (fun x e => e.apply x) (v j) else v j) := by
    induction l generalizing v with
    | nil => simp [edits]
    | cons a l ih =>
      rw [show edits i (a :: l) = some (.inr (i,a)) :: edits i l from rfl,List.foldl_cons]
      change (edits i l).foldl P.step (q,fun j => if j = i then a.apply (v j) else v j) = _
      rw [ih]
      exact Prod.ext rfl (funext fun j => by by_cases eq : j = i <;> simp [eq])
  have many (s : List (Bank J β c)) (uniq : s.Nodup) (v : Bank J β c → Word β) :
      (s.flatMap fun i => edits i (f i)).foldl P.step (q,v) = (q,fun j => if j ∈ s then
        (f j).foldl (fun x e => e.apply x) (v j) else v j) := by
    induction s generalizing v with
    | nil => simp
    | cons i s ih =>
      obtain ⟨out,nd⟩ := List.nodup_cons.mp uniq
      rw [List.flatMap_cons,List.foldl_append,one,ih nd]
      refine Prod.ext rfl (funext fun j => ?_)
      by_cases eq : j = i <;> simp [eq,out]
  unfold batch
  rw [many _ (Finset.nodup_toList Finset.univ)]
  simp

private noncomputable def expand (c : ℕ) : Option (Action J β) → List (Micro J β c)
  | some (.inl f) => [some (.inl f)]
  | some (.inr g) => batch (Sum.elim (fun j => (g j).toList) (fun _ => []))
  | none => batch (Sum.elim (fun _ => []) (fun e => e.2.val.map Edit.snoc)) ++ [none]

private theorem perform (q : Key J β c) (raw : J → Word β) (u : Linked J → Word β)
    (steps : List (Action J β)) :
    ((steps.map some).flatMap (expand c)).foldl (machine J β c).step (q,base c raw u) =
      (q,base c (steps.foldl act raw) u) := by
  induction steps using List.reverseRecOn with
  | nil => rfl
  | append_singleton steps a ih =>
    rw [List.map_append,List.map_singleton,List.flatMap_append,List.flatMap_singleton,
      List.foldl_append,ih,List.foldl_append,List.foldl_cons,List.foldl_nil]
    cases a with
    | inl f =>
      refine Prod.ext rfl (funext fun i => ?_)
      cases i <;> rfl
    | inr g =>
      rw [expand,batch_spec]
      refine Prod.ext rfl (funext fun i => ?_)
      cases i with
      | inr => rfl
      | inl j => simp only [act,base,Sum.elim_inl];cases g j <;> rfl

private theorem link (q : Key J β c) (raw : J → Word β) (u : Linked J → Word β) :
    let d := pick (compare (candidates c raw u))
    (expand c none).foldl (machine J β c).step (q,base c raw u) =
      (d,base c raw (update u d)) := by
  intro d
  have append (l x : Word β) :
      (l.map Edit.snoc).foldl (fun y e => e.apply y) x = x ++ l := by
    induction l generalizing x with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.foldl_cons,ih]
      exact List.append_assoc x [a] l
  let f : Bank J β c → List (Edit β) := Sum.elim (fun _ => []) (fun e => e.2.val.map Edit.snoc)
  have ready : (fun i => (f i).foldl (fun x e => e.apply x) (base c raw u i)) =
      candidates c raw u := by
    funext i
    cases i with
    | inl => rfl
    | inr e => exact append e.2.val (u e.1)
  rw [show expand c (none : Option (Action J β)) = batch f ++ [none] from rfl,
    List.foldl_append,batch_spec,ready]
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> rfl

private noncomputable def run (c : ℕ) (v : List (Option (Action J β))) :=
  (machine J β c).run (v.flatMap (expand c))

private theorem next (v : List (Option (Action J β))) (q : Key J β c)
    (raw : J → Word β) (u : Linked J → Word β) (steps : List (Action J β))
    (old : run c v = (q,base c raw u)) :
    let r := steps.foldl act raw
    let d := pick (compare (candidates c r u))
    run c (v ++ steps.map some ++ [none]) = (d,base c r (update u d)) := by
  unfold run Program.run at *
  rw [List.flatMap_append,List.flatMap_singleton,List.flatMap_append,
    List.foldl_append,List.foldl_append,old,perform,link]

theorem observable {A : Advice α β} (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (raw : Word α → J → Word β) (pred : ∀ w, Predicts A c w (raw w))
    (nil : ∀ i, raw [] i = []) (code : Word α → List (Option (Action J β))) (first : code [] = [])
    (step : ∀ p a, ∃ steps : List (Action J β),
      code (p ++ [a]) = code p ++ steps.map some ++ [none] ∧
      steps.foldl act (raw p) = raw (p ++ [a]))
    (read : ∀ P, Test P → Test fun w => P (code w)) : A.HasObservableMenuAt c := by
  classical
  let key := fun w => (run c (code w)).1
  let log := List.reverseRec (motive := fun _ : Word α => Word (α × Key J β c)) []
    (fun p a v => v ++ [(a,key (p ++ [a]))])
  have snoc (p a) : log (p ++ [a]) = log p ++ [(a,key (p ++ [a]))] := List.reverseRec_concat ..
  have start : log [] = [] := by simp [log]
  refine observable_of_log log key start snoc (fun d => read (fun v => (run c v).1 = d) ?_)
    fun w => ?_
  · have test := (machine J β c).test collapse (fun q _ => decide (q = d))
    exact (test.flatMap (expand c)).congr fun v => decide_eq_true_iff
  suffices Ready A c w (play (log w)) ∧
      run c (code w) = (key w,base c (raw w) (play (log w))) from this.1
  induction w using List.reverseRecOn with
  | nil =>
    rw [first,start]
    refine ⟨⟨⟨default,rfl⟩,fun _ _ => ⟨default,rfl⟩,fun _ => ⟨default,List.nil_prefix,
      by simp⟩⟩,?_⟩
    refine Prod.ext (by simp [key,first]) (funext fun i => ?_)
    cases i with
    | inr => rfl
    | inl j => exact (nil j).symm
  | append_singleton p a ih =>
    obtain ⟨steps,eq,ok⟩ := step p a
    have advance := next _ _ _ _ steps ih.2
    dsimp only at advance
    rw [← eq,ok] at advance
    have current := congrArg Prod.fst advance
    rw [snoc,play_snoc,show key (p ++ [a]) = _ from current]
    exact ⟨pick_ready ih.1 (pred _),advance⟩

end Linker
end CellularAutomata.Chunks.Replay
