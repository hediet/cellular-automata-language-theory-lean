import CellularAutomata.proofs.advice_theory.chunks.frames

/-!
# Independent scans of the fields

All fields use the same controller. Its work row is reset by the
delimiter, not by a timer chosen from an unprinted field index.
-/

namespace CellularAutomata.Advice.Unary

variable {X A B Q S : Type} {J : ℕ → List X} {f : X → Word A} {g : X → Word B}
    {d : X → ℕ}

def Fits (J : ℕ → List X) (d : X → ℕ) :=
  ∃ C, ∀ b, ((J b).map d).sum ≤ C*(b+1)

namespace Fits

theorem mono {e : X → ℕ} (h : Fits J d) (le : ∀ x, e x ≤ d x) : Fits J e := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun b => (List.sum_le_sum fun x _ => le x).trans (h b)⟩

theorem add {e : X → ℕ} (h : Fits J d) (k : Fits J e) : Fits J fun x => d x + e x := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,k⟩ := k
  refine ⟨C+D,fun b => ?_⟩
  rw [Nat.add_mul, List.sum_map_add]
  exact Nat.add_le_add (h b) (k b)

theorem mul (h : Fits J d) (k : ℕ) : Fits J fun x => k*d x := by
  obtain ⟨C,h⟩ := h
  refine ⟨k*C,fun b => ?_⟩
  rw [Nat.mul_assoc,List.sum_map_mul_left]
  exact Nat.mul_le_mul_left k (h b)

end Fits

theorem From.enclose [Alphabet A] {s : X → ℕ} {v : X → ℕ → Q}
    (h : From s v (fun x => tape (f x))) : From s v (fun x => tape (enclose (f x))) := by
  refine (h.gate (fun _ l a _ => if (l.elim true Option.isSome) then some a else none)).congr ?_
  intro x p
  have right : tape (Unary.enclose (f x)) p =
      if p ≤ (f x).length then some (tape (f x) p) else none := by
    rcases lt_trichotomy p (f x).length with lt|eq|gt
    · rw [ite_eq_left lt.le,tape,Unary.enclose,List.getElem?_append_left (by simpa using lt)]
      simp [tape,lt]
    · simp [tape,eq,Unary.enclose]
    rw [ite_eq_right (not_le.mpr gt),tape,List.getElem?_eq_none (by simp; omega)]
  rw [right]
  cases p <;> simp [line,tape]

namespace Frames

theorem fit (h : Frames J f) : Fits J (fun x => (f x).length+1) := by
  obtain ⟨C,ok⟩ := h.pack.short
  exact ⟨C,fun b => by simpa [List.length_flatMap] using ok b⟩

theorem fits (h : Frames J f) : Fits J (fun x => (f x).length) :=
  h.fit.mono fun _ => Nat.le_succ _

theorem count (h : Frames J f) : Fits J (fun _ => 1) :=
  h.fit.mono fun _ => Nat.succ_pos _

variable [Alphabet A] [Alphabet B] [Alphabet Q] {v : S → ℕ → Q}

theorem scan (h : Frames J f) (init : S) (step : S → A → S) (out : S → Word B)
    (start : Local (fun _ : S => fun _ => ()) (fun _ => v init))
    (next : ∀ a, Local v (fun x => v (step x a))) (read : Local v (fun x => tape (out x)))
    (enough : Fits J fun x => (g x).length)
    (right : ∀ x, out ((f x).foldl step init) = g x) : Frames J g := by
  let update (s : S) (i : Option A) := i.elim init (step s)
  let give (s : S) (i : Option A) := if i.isSome then [] else enclose (out s)
  have clock (a : Option A) : Local v (fun x => v (update x a)) := by
    cases a
    exact Local.trans (.const ()) start
    exact next _
  have get (a : Option A) : Local v (fun x => tape (give x a)) := by
    cases a
    exact read.enclose
    exact .empty
  have field (u : Word A) (s : S) :
      Press.run update give s (enclose u) = (init,enclose (out (u.foldl step s))) := by
    induction u generalizing s with
    | nil => simp [enclose,Press.run,update,give]
    | cons a u ih =>
      rw [show enclose (a :: u) = some a :: enclose u by rfl,Press.run,ih]
      rfl
  have done (l : List X) :
      (Press.run update give init (l.flatMap (enclose ∘ f))).2 = l.flatMap (enclose ∘ g) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons,Function.comp_apply,Press.append,field]
      simp [right,ih]
  obtain ⟨C,paid⟩ := enough.add h.count
  have initial : Built (fun _ => v init) :=
    Built.feed (.const ()) (start.specialize fun _ => init)
  refine (Press.print update give clock get h.pack (fun _ => init) initial ⟨C,fun b => ?_⟩).congr
    fun b => done _
  simpa [done,List.length_flatMap] using paid b

omit [Alphabet B] [Alphabet Q] in
theorem rev (h : Frames J f) : Frames J (fun x => (f x).reverse) := by
  refine h.scan (v := tape) [] (fun l a => a :: l) id .empty
    (fun a => (From.input _ _).push (.const a)) (From.input _ _)
    (by simpa using h.fits) ?_
  intro x
  rw [List.foldl_eq_foldr_reverse]
  simp [-List.foldr_reverse]

omit [Alphabet Q] in
theorem act (h : Frames J f) (op : Word A → Word B)
    (read : Local tape (fun x => tape (op x)))
    (small : Fits J fun x => (op (f x)).length) :
    Frames J (fun x => op (f x)) := by
  refine h.rev.scan (v := tape) [] (fun l a => a :: l) op .empty
    (fun a => (From.input _ _).push (.const a)) read small ?_
  intro x
  simp [List.foldl_eq_foldr_reverse]

theorem expand (h : Frames J f) (init : S) (step : S → A → S) (out : S → A → Word B)
    (start : Local (fun _ : S => fun _ => ()) (fun _ => v init))
    (next : ∀ a, Local v (fun x => v (step x a)))
    (read : ∀ a, Local v (fun x => tape (out x a)))
    (enough : Fits J fun x => (g x).length)
    (right : ∀ x, (Press.run step out init (f x)).2 = g x) : Frames J g := by
  let update (s : S) (i : Option A) := i.elim init (step s)
  let give (s : S) (i : Option A) := i.elim [none] (fun a => (out s a).map some)
  have clock (a : Option A) : Local v (fun x => v (update x a)) := by
    cases a
    exact Local.trans (.const ()) start
    exact next _
  have get (a : Option A) : Local v (fun x => tape (give x a)) := by
    cases a with
    | none => exact .list [none]
    | some a => exact ((read a).map (Option.map some)).congr fun _ _ => by simp [tape,give]
  have field (u : Word A) (s : S) :
      Press.run update give s (enclose u) = (init,enclose (Press.run step out s u).2) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih =>
      rw [show enclose (a :: u) = some a :: enclose u by rfl,Press.run,ih]
      simp [enclose,Press.run,update,give]
  have done (l : List X) :
      Press.run update give init (l.flatMap (enclose ∘ f)) = (init,l.flatMap (enclose ∘ g)) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons,Function.comp_apply,Press.append,field]
      simp [right,ih]
  obtain ⟨C,paid⟩ := enough.add h.count
  have initial : Built (fun _ => v init) :=
    Built.feed (.const ()) (start.specialize fun _ => init)
  refine (Press.print update give clock get h.pack (fun _ => init) initial ⟨C,fun b => ?_⟩).congr
    fun b => congrArg Prod.snd (done (J b))
  simpa [done,List.length_flatMap] using paid b

end Frames
end CellularAutomata.Advice.Unary
