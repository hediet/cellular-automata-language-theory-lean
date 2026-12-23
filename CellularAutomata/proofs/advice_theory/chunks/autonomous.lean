import CellularAutomata.proofs.advice_theory.chunks.observable
import CellularAutomata.proofs.constructions.speedup_compressed

/-!
# Autonomous schedules on unary inputs

The step between the exterior and the unary half-line is aligned with
every block size. Thus an autonomous command stream can be sampled at
any fixed positive period, without a startup delay or a time collapse.
-/

namespace CellularAutomata.Advice.Unary

open CellAutomaton FiniteStateTransducer

variable {X β : Type} [Alphabet X] [Alphabet β]

def ray : Config (Option Unit) := fun p => if p < 0 then none else some ()

omit [Alphabet X] in
theorem on_ray (C : CArtTransducer Unit X) (w : Word Unit) (t : ℕ) (ht : t < w.length) :
    C.trace ⟬w⟭ t = C.trace ray t := by
  apply congrArg C.project
  apply nextt_locality
  intro p hp
  rw [embed_word_at_eq,embed_config_apply]
  unfold ray
  split_ifs with h g g
  · simp [Word.range] at h; omega
  · rfl
  · rfl
  · simp [Word.range] at h; omega

private theorem aligned (k : ℕ) [NeZero k] :
    SpeedupKx.compress k ray = fun p _ => ray p := by
  funext p j
  have pos : 0 < k := NeZero.pos k
  change ray (p * k + j) = ray p
  unfold ray
  by_cases h : p < 0
  · have le := Int.mul_le_mul_of_nonneg_right (show p ≤ -1 by omega) (Int.natCast_nonneg k)
    rw [neg_one_mul] at le
    rw [ite_eq_left h,ite_eq_left (by omega)]
  · have le := Int.mul_nonneg (le_of_not_gt h) (Int.natCast_nonneg k)
    rw [ite_eq_right h,ite_eq_right (by omega)]

theorem sample (C : CArtTransducer Unit X) (k : ℕ) [NeZero k] :
    ∃ D : CArtTransducer Unit X, ∀ w : Word Unit, ∀ t < w.length,
      D.trace ⟬w⟭ t = C.trace ray (k*t) := by
  let e : SpeedupKx := ⟨k,Option Unit,X,C⟩
  let D := (e.C.map_embed (fun a : Option Unit => fun _ => a)).map_project (fun f => f 0)
  refine ⟨D,fun w t ht => (on_ray D w t ht).trans ?_⟩
  have eq := congrArg (fun f : Config (Fin k → X) => f 0 0) (e.spec (c := ray) t)
  change e.C.comp ⦋SpeedupKx.compress k ray⦌ t 0 0 =
    C.comp ⦋ray⦌ (k*t) (0 * (k : ℤ) + ((0 : Fin k) : ℤ)) at eq
  rw [aligned,zero_mul,zero_add,Fin.val_zero,Int.natCast_zero] at eq
  exact eq

/-- A fixed register is designated for output. A varying designation
can instead duplicate that tick's chosen instruction in this register. -/
def Paced (A : Advice Unit β) (k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Alphabet I) (out : I) (u : ℕ → I → Word β)
    (Y : Type) (_ : Alphabet Y) (C : CArtTransducer Unit Y) (move : Y → I → I × Word β),
    (∀ i, u 0 i = []) ∧ (∀ n, u n out = A (List.replicate n ())) ∧
    ∀ n i, let r := move (C.trace ray (k*n)) i
           u (n+1) i = u n r.1 ++ r.2

variable {A : Advice Unit β}

theorem Paced.chunked {k : ℕ} [NeZero k] (h : Paced A k) : A.IsChunked := by
  obtain ⟨I,inst,out,u,Y,fin,C,move,empty,done,step⟩ := h
  obtain ⟨D,read⟩ := sample C k
  let M : FiniteStateTransducer Y (I × Y) :=
    { Q := I × I × Y
      q0 := (out,default)
      δ q d := ((move d q.1).1,q.1,d)
      f := Prod.snd }
  let emit := fun x : I × Y => (move x.2 x.1).2
  refine ⟨_,inferInstance,⟨_,D,M⟩,emit,fun w => ?_⟩
  have run (v : Word Unit) (q : M.Q) :
      (M.scanr_q q (D.trace_rt v)).flatMap emit = u v.length q.1 := by
    induction v using List.reverseRecOn generalizing q with
    | nil => rw [List.length_nil,empty]; rfl
    | append_singleton p a ih =>
      rw [CArtTransducer.trace_rt_snoc,read _ _ (by simp),scanr_q_append,List.flatMap_append,
        ih,List.length_append,List.length_singleton,step]
      exact congrArg (_ ++ ·) (List.flatMap_singleton emit _)
  exact (run w M.q0).trans ((done w.length).trans
    (congrArg A.f (List.eq_replicate_iff.mpr ⟨rfl,fun _ _ => Subsingleton.elim ..⟩).symm))

theorem paced_iff_chunked (A : Advice Unit β) :
    (∃ k, 0 < k ∧ Paced A k) ↔ A.IsChunked := by
  constructor
  · rintro ⟨k,pos,h⟩
    let _ : NeZero k := ⟨pos.ne'⟩
    exact h.chunked
  intro h
  obtain ⟨c,g⟩ := isChunked_iff_exists_chunkedAt.mp h
  obtain ⟨I,inst,out,u,Y,fin,C,move,empty,done,step⟩ := g.table
  refine ⟨1,by decide,I,inst,out,fun n => u (List.replicate n ()),Y,fin,C,
    fun d i => ((move d i).1,(move d i).2.val),empty,fun _ => done _,fun n i => ?_⟩
  let p := List.replicate n ()
  have eq : List.replicate (n+1) () = p ++ [()] := by
    rw [List.replicate_add]; rfl
  have e := step p () i
  have read := on_ray C (p ++ [()]) n (by simp [p])
  have value : (C.final_output_probe A).value (p ++ [()]) = C.trace ray n := by
    change C.trace ⟬p ++ [()]⟭ ((p ++ [()]).length-1) = _
    simpa [p] using read
  dsimp only
  rw [one_mul,eq,← value]
  exact e

namespace Blocks

/-- Size of the current epoch at the one-based tick `n`. -/
def size : ℕ → ℕ
  | 0 => 1
  | n+1 => if n+1 = 2 * size n then n+1 else size n

theorem range (n : ℕ) : size n ≤ n+1 ∧ n < 2 * size n ∧ (0 < n → size n ≤ n) := by
  induction n with
  | zero => decide
  | succ n ih => rw [size]; split <;> omega

variable {I : Type} [Alphabet I]

/-- Row `b` gives a plan for ticks `1 .. 2*b-1`. It need not agree with
any other row before its designated output. -/
def bank (move : X → I → I × Word β) (plan : ℕ → ℕ → X) (b : ℕ) : ℕ → I → Word β
  | 0, _ => []
  | n+1, i =>
    let r := move (plan b (n+1)) i
    bank move plan b n r.1 ++ r.2

abbrev Signal (X : Type) := Bool × Option X × X × X

/-- On a boundary, take over the prepared bank and restart preparation
from empty. Tick one instead executes the first plan's sole instruction. -/
def signal (plan : ℕ → ℕ → X) (n : ℕ) : Signal X :=
  let b := size (n+1)
  let j := 2 * (n+1-b)
  (decide (n+1 = b), if n ≠ 0 ∧ n+1 = b then none else some (plan b (n+1)),
    plan (2*b) (j+1),plan (2*b) (j+2))

private abbrev Slot (I : Type) := Option (Bool × I)

private def joint (move : X → I → I × Word β) (x : Signal X) : Slot I → Slot I × Word β
  | none => (none,[])
  | some (false,i) =>
    match x.2.1 with
    | none => (some (true,i),[])
    | some a => (some (false,(move a i).1),(move a i).2)
  | some (true,i) =>
    let r := move x.2.2.2 i
    let s := move x.2.2.1 r.1
    (if x.1 then none else some (true,s.1),s.2 ++ r.2)

variable (move : X → I → I × Word β) (plan : ℕ → ℕ → X)

private def state (n : ℕ) : Slot I → Word β
  | none => []
  | some (false,i) => bank move plan (size n) n i
  | some (true,i) => bank move plan (2*size n) (2*(n+1-size n)) i

omit [Alphabet X] [Alphabet β] [Alphabet I] in
private theorem update (n : ℕ) (i : Slot I) :
    let r := joint move (signal plan n) i
    state move plan (n+1) i = state move plan n r.1 ++ r.2 := by
  obtain _|⟨_ | _,i⟩ := i
  · rfl
  · by_cases turn : n+1 = 2*size n
    · have nz : n ≠ 0 := by rintro rfl; simp [size] at turn
      have eq : 2*(n+1-size n) = n+1 := by omega
      have start : size (n+1) = n+1 := by rw [size,ite_eq_left turn]
      simp [state,signal,start,nz,joint,eq,← turn]
    · have stay : size (n+1) = size n := by rw [size,ite_eq_right turn]
      have no : ¬(n ≠ 0 ∧ n+1 = size n) := by
        have := range n
        omega
      simp only [state,signal,stay,ite_eq_right no,joint]
      rw [bank]
  · have h := range (n+1)
    have advance : 2*(n+1+1-size (n+1)) = 2*(n+1-size (n+1))+2 := by omega
    simp only [state,advance,signal,joint]
    simp only [bank]
    by_cases reset : n+1 = size (n+1)
    · simp [← reset,bank]
    · have stay : size (n+1) = size n := by
        rw [size] at reset ⊢
        split <;> simp_all
      rw [stay] at reset
      simp only [decide_eq_true_eq,ite_eq_right reset,stay,List.append_assoc]

theorem chunked {k : ℕ} [NeZero k] (out : I)
    (correct : ∀ b n, 0 < n → n < 2*b → bank move plan b n out = A (List.replicate n ()))
    (C : CArtTransducer Unit (Signal X))
    (stream : ∀ n, C.trace ray (k*n) = signal plan n) : A.IsChunked := by
  apply Paced.chunked (k := k)
  refine ⟨Slot I,inferInstance,some (false,out),state move plan,Signal X,inferInstance,
    C,joint move,?_,?_,?_⟩
  · rintro (_|⟨_|_,i⟩) <;> rfl
  · rintro (_|n)
    · exact (List.eq_nil_of_length_eq_zero (by simp : (A (List.replicate 0 ())).length = 0)).symm
    exact correct _ _ (Nat.succ_pos _) (range _).2.1
  · intro n i
    rw [stream]
    exact update move plan n i

end Blocks

end CellularAutomata.Advice.Unary
