import CellularAutomata.proofs.advice_theory.chunks.lookup

/-!
# Indexed words and unary quantities

An indexed word is a bounded expansion of an eliminable track on nonempty
inputs. The empty case is decided separately by the consumer. This lets
us use constants even at length zero, and lets indices range up to any
fixed multiple of the input length, not just over its positions.
-/

namespace CellularAutomata

open MenuTests

namespace MenuTests.Test

variable {X : Type} [Alphabet X] {P Q : Word X → Prop}

theorem fixed (p : Prop) : Test fun _ : Word X => p :=
  fold (fun _ _ => ()) () (fun _ => p)

theorem imp (h : Test P) (k : Test Q) : Test fun w => P w → Q w :=
  (h.neg.disj k).congr fun _ => or_iff_not_imp_left.trans (by simp)

theorem onNonempty (h : Test P) (eq : ∀ w, w ≠ [] → (P w ↔ Q w)) : Test Q := by
  have ne : Test fun w : Word X => w ≠ [] :=
    (marked fun _ => true).congr fun w => by cases w <;> simp
  refine ((ne.conj h).disj (ne.neg.conj (fixed (Q [])))).congr ?_
  intro w
  by_cases e : w = []
  · simp [e]
  simp [e,eq w e]

end MenuTests.Test

namespace Indexed

abbrev Collapsed := Fact (ℒ (CA_rt Bool) = ℒ (CA_lt Bool))

variable {X Y Z α β I : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]

def Letter (f : Word X → α) : Prop := ∀ a, Test fun w => f w = a

namespace Letter

variable {f : Word X → α} {g : Word X → β}

theorem const (a : α) : Letter (fun _ : Word X => a) := fun _ => Test.fixed _

omit [Alphabet X] [Alphabet Y] in
theorem lift (h : Letter f) (π : Y → X) : Letter (fun w => f (w.map π)) :=
  fun a => (h a).pull π

omit [Alphabet X] in
theorem congr (h : Letter f) {g : Word X → α} (e : ∀ w, f w = g w) : Letter g :=
  funext e ▸ h

theorem test [Fintype α] (h : Letter f) (P : α → Prop) : Test fun w => P (f w) :=
  (Test.any fun a => (h a).conj (Test.fixed (P a))).congr fun _ => by simp

theorem map [Fintype α] (h : Letter f) (k : α → β) : Letter fun w => k (f w) :=
  fun b => h.test (fun a => k a = b)

theorem pair (h : Letter f) (k : Letter g) : Letter fun w => (f w,g w) :=
  fun z => ((h z.1).conj (k z.2)).congr fun _ => by rw [Prod.ext_iff]

theorem pi [Fintype I] {v : Word X → I → α} (h : ∀ i, Letter fun w => v w i) :
    Letter v :=
  fun b => (Test.all fun i => h i (b i)).congr fun _ => funext_iff.symm

theorem branch {P : Word X → Prop} [DecidablePred P] (t : Test P)
    {g : Word X → α} (h : Letter f) (k : Letter g) :
    Letter fun w => if P w then f w else g w := by
  intro a
  exact ((t.conj (h a)).disj (t.neg.conj (k a))).congr fun w => by by_cases e : P w <;> simp [e]

theorem bit {P : Word X → Prop} [DecidablePred P] (t : Test P) :
    Letter fun w => decide (P w) := by
  rintro (_|_)
  · exact t.neg.congr fun _ => by simp
  exact t.congr fun _ => by simp

theorem option {v : Word X → Option α} [Fintype α]
    (h : ∀ a, Test fun w => v w = some a) : Letter v := by
  rintro (_|a)
  · exact (Test.any h).neg.congr fun w => by cases v w <;> simp
  exact h a

end Letter

def Row (v : Word X → Word α) : Prop :=
  ∃ (D : Type) (_ : Alphabet D) (A : Advice X D) (_ : A.rt_closed) (emit : D → Word α),
    ∀ w, w ≠ [] → (A w).flatMap emit = v w

def Qty (n : Word X → ℕ) := Row fun w => List.replicate (n w) ()

variable {v u : Word X → Word α} {n m : Word X → ℕ}

namespace Row

theorem congr (h : Row v) (e : ∀ w, w ≠ [] → v w = u w) : Row u := by
  obtain ⟨D,d,A,cl,f,ok⟩ := h
  exact ⟨D,d,A,cl,f,fun w ne => (ok w ne).trans (e w ne)⟩

theorem of_closed [Alphabet α] {A : Advice X α} (cl : A.rt_closed) : Row A.f :=
  ⟨α,inferInstance,A,cl,fun a => [a],fun _ _ => by simp⟩

theorem input : Row (fun w : Word X => w) := by
  have h := of_closed (two_stage_is_rt_closed (ca_to_two_stage (ca_trace_id_word X)))
  rwa [ca_to_two_stage_spec,ca_trace_id_scan_temporal] at h

theorem flatMap (h : Row v) (g : α → Word β) : Row fun w => (v w).flatMap g := by
  obtain ⟨D,d,A,cl,f,ok⟩ := h
  exact ⟨D,d,A,cl,fun a => (f a).flatMap g,fun w ne => by rw [← List.flatMap_assoc,ok w ne]⟩

theorem map (h : Row v) (g : α → β) : Row fun w => (v w).map g :=
  (h.flatMap fun x => [g x]).congr fun _ _ => List.map_eq_flatMap.symm

theorem lift (h : Row v) (π : Y → X) : Row fun w => v (w.map π) := by
  obtain ⟨D,d,A,cl,f,ok⟩ := h
  have left : (A.lift π).rt_closed := by
    intro Z _ σ
    have eq : (A.lift π).lift σ = A.lift (π ∘ σ) := by
      unfold Advice.lift
      simp [List.map_map]
    rw [eq]
    exact cl Z _
  exact ⟨D,d,A.lift π,left,f,fun w ne => ok _ (by simpa)⟩

theorem length (h : Row v) : Qty fun w => (v w).length :=
  (h.map fun _ => ()).congr fun _ _ => List.map_const'

theorem bound (h : Row v) : ∃ k, ∀ w, w ≠ [] → (v w).length ≤ k*w.length := by
  obtain ⟨D,d,A,cl,f,ok⟩ := h
  let k := Finset.univ.sup fun a => (f a).length
  refine ⟨k,fun w ne => ?_⟩
  rw [← ok w ne,← advice_len A w]
  exact Chunks.flatMap_length_le f
    (fun _ => Finset.le_sup (f := fun a => (f a).length) (Finset.mem_univ _)) _

theorem read [Alphabet α] (h : Row v) {P : Word α → Prop} (test : Test P) :
    Test fun w => P (v w) := by
  obtain ⟨D,d,A,cl,f,ok⟩ := h
  exact ((test.flatMap f).read cl).onNonempty fun w ne => by rw [ok w ne]

private theorem both {z : Word X → Word β} (h : Row v) (g : Row z) :
    ∃ (D : Type) (_ : Alphabet D) (A : Advice X D) (_ : A.rt_closed)
      (f : D → Word α) (k : D → Word β), ∀ w, w ≠ [] →
        (A w).flatMap f = v w ∧ (A w).flatMap k = z w := by
  obtain ⟨D,_,A,a,f,hf⟩ := h
  obtain ⟨E,_,B,b,k,hk⟩ := g
  refine ⟨D × E,inferInstance,A.zip B,A.rt_closed_zip B a b,fun x => f x.1,fun x => k x.2,
    fun w ne => ?_⟩
  change (((A w ⨂ B w).flatMap _) = _ ∧ ((A w ⨂ B w).flatMap _) = _)
  rw [← List.flatMap_map Prod.fst f,← List.flatMap_map Prod.snd k,List.map_fst_zip (by simp),
    List.map_snd_zip (by simp),hf w ne,hk w ne]
  exact ⟨rfl,rfl⟩

theorem pre [Alphabet α] (h : Row v) (g : Row u) : Test fun w => v w <+: u w := by
  obtain ⟨D,_,A,cl,f,k,ok⟩ := h.both g
  exact ((Test.isPrefix f k).read cl).onNonempty fun w ne => by rw [(ok w ne).1,(ok w ne).2]

theorem eq [Alphabet α] (h : Row v) (g : Row u) : Test fun w => v w = u w := by
  obtain ⟨D,_,A,cl,f,k,ok⟩ := h.both g
  exact ((Test.equal f k).read cl).onNonempty fun w ne => by rw [(ok w ne).1,(ok w ne).2]

theorem get [Alphabet α] (h : Row v) (g : Qty n) : Letter fun w => (v w)[n w]? := by
  obtain ⟨D,_,A,cl,f,k,ok⟩ := h.both g
  exact Letter.option fun a => ((Test.atLength f k a).read cl).onNonempty fun w ne => by
    rw [(ok w ne).1,(ok w ne).2,List.length_replicate]

theorem count (h : Row v) (p : α → Bool) : Qty fun w => (v w).countP p := by
  have raw := (h.flatMap fun a => if p a then [a] else []).length
  refine raw.congr fun w _ => ?_
  dsimp only
  rw [List.countP_eq_length_filter]
  have e (l : Word α) : (l.flatMap fun a => if p a then [a] else []) = l.filter p := by
    induction l with
    | nil => rfl
    | cons a l ih => cases h : p a <;> simp [h,ih]
  rw [e]

end Row

namespace Qty

theorem congr (h : Qty n) (e : ∀ w, w ≠ [] → n w = m w) : Qty m :=
  Row.congr h fun w ne => by rw [e w ne]

theorem bound (h : Qty n) : ∃ k, ∀ w, w ≠ [] → n w ≤ k*w.length := by
  simpa using Row.bound h

theorem lift (h : Qty n) (π : Y → X) : Qty fun w => n (w.map π) := Row.lift h π

theorem len : Qty (fun w : Word X => w.length) := Row.input.length

theorem marks (p : X → Bool) : Qty fun w : Word X => w.countP p := Row.input.count p

theorem le (h : Qty n) (k : Qty m) : Test fun w => n w ≤ m w :=
  (Row.pre h k).congr fun _ => by simp [List.prefix_replicate_iff]

theorem eq (h : Qty n) (k : Qty m) : Test fun w => n w = m w :=
  (Row.eq h k).congr fun _ => by simp [List.replicate_inj]

theorem lt (h : Qty n) (k : Qty m) : Test fun w => n w < m w :=
  (k.le h).neg.congr fun _ => not_le

theorem add (h : Qty n) (k : Qty m) : Qty fun w => n w + m w := by
  obtain ⟨D,_,A,cl,f,g,ok⟩ := Row.both h k
  refine ⟨D,inferInstance,A,cl,fun x => f x ++ g x,fun w ne => ?_⟩
  refine List.eq_replicate_iff.mpr ⟨?_,fun _ _ => rfl⟩
  simp only [List.length_flatMap,List.length_append,List.sum_map_add]
  rw [← List.length_flatMap,← List.length_flatMap,(ok w ne).1,(ok w ne).2,
    List.length_replicate,List.length_replicate]

theorem zero : Qty (fun _ : Word X => 0) :=
  (Row.input.flatMap fun _ => ([] : Word Unit)).congr fun _ _ => by simp

theorem mul (h : Qty n) (k : ℕ) : Qty fun w => k*n w := by
  induction k with
  | zero => simpa using (zero (X := X))
  | succ k ih => simpa only [Nat.succ_mul] using ih.add h

end Qty
end Indexed
end CellularAutomata
