import CellularAutomata.proofs.advice_theory.chunks.meters

/-!
# Running one control tape on many adjacent blocks

A certified step on a block must work for every pair of outside
neighbours. Thus a common instruction can be used on an arbitrary
number of blocks, even when the partition changes during the run.
-/

namespace CellularAutomata.Advice.Unary

namespace Section

variable {A B C : Type}

abbrev Gate (A B : Type) := Option A → A → Option A → B

def apply (r : Gate A B) (w : Word A) :=
  w.mapIdx fun i a => r (if i = 0 then none else w[i-1]?) a w[i+1]?

theorem local_apply [Alphabet A] [Alphabet B] (r : Gate A B) :
    Local tape (fun w => tape (apply r w)) := by
  refine ((From.input _ tape).gate
    (fun _ l c a => c.map fun b => r l.join b a)).congr ?_
  intro w p
  cases p <;> simp [apply,line,tape]

structure Changes (r : Gate A A) (u v : Word A) : Prop where
  size : v.length = u.length
  atSite : ∀ i (hi : i < u.length) l a,
    (0 < i → l = u[i-1]?) → (i+1 < u.length → a = u[i+1]?) →
    r l u[i] a = v[i]'(size.symm ▸ hi)

variable {u v w x : Word A} {r : Gate A A}

theorem Changes.exact (h : Changes r u v) : apply r u = v := by
  unfold apply
  refine List.ext_getElem (by simp [h.size]) ?_
  intro i hi _
  rw [List.getElem_mapIdx]
  exact h.atSite _ _ _ _ (fun pos => ite_eq_right pos.ne') (fun _ => rfl)

theorem Changes.pair (h : Changes r u v) (k : Changes r w x) :
    Changes r (u ++ w) (v ++ x) := by
  refine ⟨by simp [h.size,k.size],?_⟩
  intro i hi l a left right
  rw [List.length_append] at hi right
  by_cases lt : i < u.length
  · rw [List.getElem_append_left lt,List.getElem_append_left (by rw [h.size];exact lt)]
    exact h.atSite i lt l a
      (fun pos => (left pos).trans (List.getElem?_append_left (by omega)))
      (fun more => (right (by omega)).trans (List.getElem?_append_left more))
  rw [List.getElem_append_right (by omega : u.length ≤ i),
    List.getElem_append_right (by rw [h.size]; omega : v.length ≤ i)]
  have eq := k.atSite (i-u.length) (by omega) l a (fun pos => by
    rw [left (by omega),List.getElem?_append_right (by omega)]
    congr 1; omega) (fun more => by
    rw [right (by omega),List.getElem?_append_right (by omega)]
    congr 1; omega)
  simpa only [h.size] using eq

inductive Runs (program : C → Gate A A) : Word A → Word C → Word A → Prop
  | nil (u : Word A) : Runs program u [] u
  | cons {u v w : Word A} {c cs} (here : Changes (program c) u v) (rest : Runs program v cs w) :
      Runs program u (c :: cs) w

variable {program : C → Gate A A} {cs ys : Word C}

theorem Runs.done (h : Runs program u cs v) : cs.foldl (fun w c => apply (program c) w) u = v := by
  induction h with
  | nil => rfl
  | cons step _ ih => rw [List.foldl_cons,step.exact,ih]

theorem Runs.thenDo (h : Runs program u cs v) (k : Runs program v ys w) :
    Runs program u (cs ++ ys) w := by
  induction h with
  | nil => exact k
  | cons step _ ih => exact .cons step (ih k)

theorem Runs.pair (h : Runs program u cs v) (k : Runs program w cs x) :
    Runs program (u ++ w) cs (v ++ x) := by
  induction h generalizing w with
  | nil => cases k; exact .nil _
  | cons step _ ih =>
    cases k with
    | cons first rest => exact .cons (step.pair first) (ih rest)

theorem run {X : Type} {J : ℕ → List X} {data output : X → Word A} {code : X → Word C}
    [Alphabet A] [Alphabet C] (source : Frames J data) (cmd : Frames J code)
    (correct : ∀ x, Runs program (data x) (code x) (output x)) :
    Frames J output := by
  let step (w : Word A) (z : A ⊕ C) :=
    z.elim (fun a => a :: w) (fun c => apply (program c) w)
  have localStep (z) : Local tape (fun w => tape (step w z)) := by
    cases z with
    | inl a => exact (From.input _ tape).push (.const a)
    | inr c => exact local_apply _
  have len (w : Word A) (p : Word C) :
      (p.foldl (fun s c => apply (program c) s) w).length = w.length := by
    induction p generalizing w <;> simp_all [apply]
  refine ((source.rev.map Sum.inl).append (cmd.map Sum.inr)).scan (v := tape) [] step id
    .empty localStep (From.input _ _) (source.fits.mono fun x => ?_) ?_
  · exact ((congrArg List.length (correct x).done).symm.trans (len _ _)).le
  intro x
  rw [List.foldl_append,List.foldl_map,List.foldl_map]
  have load : (data x).reverse.foldl (fun w a => step w (.inl a)) [] = data x := by
    simp [step,List.foldl_eq_foldr_reverse]
  rw [load]
  exact (correct x).done

end Section
end CellularAutomata.Advice.Unary
