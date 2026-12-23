import CellularAutomata.proofs.advice_theory.chunks.producer

/-!
# Running finite planners on the infinite unary clock

Give a planner the initial segment of length `b` and allow `K*b` local
steps with root broadcast. It leaves the commands of plan `2*b` in
consecutive cells. While draining the first half two at a time, read
the saved half of the preceding plan one at a time. The unread half
becomes the saved tape, with one hold instruction prepended.
-/

namespace CellularAutomata.Advice.Unary

open Chunks.Replay

variable {Q X : Type}

structure Planner (Q X : Type) where
  start : Bool → Q
  step : Q → Option Q → Q → Q → Q
  read : Q → X

namespace Planner

variable (M : Planner Q X) (K : ℕ) (plan : ℕ → ℕ → X)

def run (b : ℕ) : ℕ → ℕ → Q
  | 0,p => M.start (decide (p < b))
  | t+1,0 => M.step (run b t 0) none (run b t 0) (run b t 1)
  | t+1,p+1 => M.step (run b t 0) (some (run b t p)) (run b t (p+1)) (run b t (p+2))

def Builds :=
  ∀ b, 0 < b → ∀ i, i+1 < 4*b → M.read (M.run b (K*b) i) = plan (2*b) (i+1)

private abbrev Past (X : Type) := Bool × Option X

set_option synthInstance.maxSize 512 in
private structure Cell (Q X : Type) (K : ℕ) where
  phase : Option (Fin (K+1))
  span : Bool
  timer : Bool
  old : Past X
  work : Q
  first : Option X
  deriving Inhabited, DecidableEq, Fintype

private def beginBlock (m : Bool) (old : Past X) : Cell Q X K :=
  ⟨some 0,m,m,old,M.start m,none⟩

private def line : Relay Unit (Cell Q X K) where
  seed := ⟨none,false,false,(false,none),M.start false,none⟩
  step _ root l c r :=
    match root.phase with
    | none => M.beginBlock K l.isNone (l.isNone,some (plan 1 1))
    | some i =>
      if h : i.val < K then
        if root.timer then
          { c with timer := r.timer, work := M.step root.work (l.map Cell.work) c.work r.work }
        else
          { c with phase := some ⟨i.val+1,by omega⟩, timer := c.span }
      else if root.timer then
        if root.first.isNone then
          { c with work := r.work, first := some (M.read c.work) }
        else
          { c with span := l.elim true Cell.span, timer := r.timer, old := r.old,
                   work := r.work, first := none }
      else
        M.beginBlock K c.span (l.isNone,l.map fun d => M.read d.work)

private def machine : Producer (Cell Q X K) (Blocks.Signal X) where
  line := M.line K plan
  emit c := c.first.map fun x => (c.old.1,c.old.2,x,M.read c.work)

private def frame (b : ℕ) (v : ℕ → Past X) (i : Fin (K+1)) (j p : ℕ) : Cell Q X K :=
  if i.val < K then
    ⟨some i,decide (p < b),decide (p+j < b),v p,M.run b (i.val*b+j) p,none⟩
  else
    ⟨some i,decide (p < b+j),decide (p+j < b),v (p+j),M.run b (K*b) (p+2*j),none⟩

private def half (b : ℕ) (v : ℕ → Past X) (j p : ℕ) : Cell Q X K :=
  ⟨some (Fin.last K),decide (p < b+j),decide (p+j < b),v (p+j),
    M.run b (K*b) (p+2*j+1),some (M.read (M.run b (K*b) (p+2*j)))⟩

private def saved (b : ℕ) : ℕ → Past X
  | 0 => (true,none)
  | p+1 => (false,some (M.read (M.run b (K*b) (p+2*b))))

variable {M K plan} {b j : ℕ} {v : ℕ → Past X} {i : Fin (K+1)}

private theorem fresh (M : Planner Q X) (K b : ℕ) (v : ℕ → Past X) (i : Fin (K+1)) (p : ℕ) :
    M.frame K b v i 0 p =
      ⟨some i,decide (p < b),decide (p < b),v p,M.run b (i.val*b) p,none⟩ := by
  rw [frame]
  split
  · rfl
  next h => rw [show i.val = K by omega]; rfl

private theorem build (lt : i.val < K) (more : j < b) :
    (M.machine K plan).advance (M.frame K b v i j) = M.frame K b v i (j+1) := by
  funext p
  cases p <;> simp [Producer.advance,machine,line,frame,lt,more,run,Nat.add_assoc,
    Nat.add_right_comm _ 1 j]
  omega

private theorem restart (lt : i.val < K) :
    (M.machine K plan).advance (M.frame K b v i b) =
      M.frame K b v ⟨i.val+1,by omega⟩ 0 := by
  funext p
  rw [fresh]
  cases p <;> simp [Producer.advance,machine,line,frame,lt,Nat.succ_mul]

private theorem takeFirst (more : j < b) :
    (M.machine K plan).advance (M.frame K b v (Fin.last K) j) = M.half K b v j := by
  funext p
  cases p <;> simp [Producer.advance,machine,line,frame,half,more,Nat.add_right_comm _ 1 (2*j)]

private theorem takeSecond (more : j < b) :
    (M.machine K plan).advance (M.half K b v j) = M.frame K b v (Fin.last K) (j+1) := by
  funext p
  cases p <;> simp [Producer.advance,machine,line,frame,half,more,Nat.mul_succ,
    Nat.add_right_comm _ 1 j,Nat.add_right_comm _ 1 (2*j),Nat.add_assoc]
  rw [show 1+(j+1) = j+2 by omega,show 1+(2*j+2) = 2*j+3 by omega]
  simp only [and_true]
  omega

private theorem handoff (b : ℕ) :
    (M.machine K plan).advance (M.frame K b v (Fin.last K) b) =
      M.frame K (2*b) (M.saved K b) 0 0 := by
  funext p
  rw [fresh]
  cases p <;> simp [Producer.advance,machine,line,frame,beginBlock,saved,run,two_mul]

private def Ready (M : Planner Q X) (K : ℕ) (plan : ℕ → ℕ → X)
    (t n : ℕ) (row : ℕ → Cell Q X K) :=
  (M.machine K plan).run t = row ∧
    (M.machine K plan).written t = (List.range n).map (Blocks.signal plan)

variable {t n : ℕ} {u w : ℕ → Cell Q X K}

private theorem Ready.silent (h : M.Ready K plan t n u)
    (next : (M.machine K plan).advance u = w) (off : (u 0).first = none) :
    M.Ready K plan (t+1) n w := by
  refine ⟨by rw [Producer.run,h.1,next],?_⟩
  rw [Producer.written,h.1,h.2]
  simp [machine,off]

private theorem clear (M : Planner Q X) (v : ℕ → Past X) (i : Fin (K+1)) (b j : ℕ) :
    (M.frame K b v i j 0).first = none := by unfold frame; split <;> rfl

private theorem compute (h : M.Ready K plan t n (M.frame K b v 0 0)) (a : ℕ) (ha : a ≤ K) :
    M.Ready K plan (t+a*(b+1)) n (M.frame K b v ⟨a,by omega⟩ 0) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    let i : Fin (K+1) := ⟨a,by omega⟩
    have lt : i.val < K := ha
    have stage (j : ℕ) (le : j ≤ b) :
        M.Ready K plan (t+a*(b+1)+j) n (M.frame K b v i j) := by
      induction j with
      | zero => exact ih (by omega)
      | succ j step => exact (step (by omega)).silent (build lt le) (clear ..)
    rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
    exact (stage b le_rfl).silent (restart lt) (clear ..)

private def Good (M : Planner Q X) (K : ℕ) (plan : ℕ → ℕ → X) (b : ℕ) :=
  0 < b ∧ Blocks.size b = b ∧ ∃ t v, t ≤ 1+(2*K+3)*(b-1) ∧
    M.Ready K plan t (b-1) (M.frame K b v 0 0) ∧
    ∀ j < b, v j = (decide (j = 0),if b ≠ 1 ∧ j = 0 then none else some (plan b (b+j)))

private theorem initial (M : Planner Q X) (K : ℕ) (plan : ℕ → ℕ → X) : M.Good K plan 1 := by
  have one : Blocks.size 1 = 1 := rfl
  refine ⟨by decide,one,1,fun j => (decide (j = 0),some (plan 1 1)),by simp,⟨?_,rfl⟩,?_⟩
  · funext p
    rw [fresh]
    cases p <;> rfl
  intro j hj
  simp [show j = 0 by omega]

private theorem inside (atStart : Blocks.size b = b) (more : j < b) :
    Blocks.size (b+j) = b := by
  induction j with
  | zero => exact atStart
  | succ j ih =>
    rw [← Nat.add_assoc,Blocks.size,ih (by omega),ite_eq_right (by omega)]

private theorem grow (spec : M.Builds K plan) (h : M.Good K plan b) : M.Good K plan (2*b) := by
  obtain ⟨pos,base,t,v,time,ready,old⟩ := h
  have drain (j : ℕ) (le : j ≤ b) :
      M.Ready K plan (t+K*(b+1)+2*j) (b-1+j) (M.frame K b v (Fin.last K) j) := by
    induction j with
    | zero => rw [Nat.mul_zero,Nat.add_zero]; exact compute ready K le_rfl
    | succ j ih =>
      have first := (ih (by omega)).silent (takeFirst le) (clear ..)
      rw [Nat.mul_succ 2 j,← Nat.add_assoc]
      refine ⟨by rw [Producer.run,first.1,takeSecond le],?_⟩
      rw [Producer.written,first.1,first.2,← Nat.add_assoc (b-1) j,List.range_succ,
        List.map_append,List.map_singleton]
      have eq : b-1+j+1 = b+j := by omega
      have out : (M.machine K plan).emit (M.half K b v j 0) = some (Blocks.signal plan (b-1+j)) := by
        rw [Blocks.signal,eq,inside base le]
        simp only [machine,half,Option.map_some,Nat.zero_add,old j le,
          spec b pos (2*j) (by omega),spec b pos (2*j+1) (by omega),
          show b-1+j ≠ 0 ∧ j = 0 ↔ b ≠ 1 ∧ j = 0 by omega,
          Nat.add_sub_cancel_left,show b+j = b ↔ j = 0 by omega]
      rw [out]; rfl
  have finish := (drain b le_rfl).silent (handoff b) (clear ..)
  have same : b-1+b = 2*b-1 := by omega
  rw [same] at finish
  refine ⟨by omega,?_,_,_,?_,finish,?_⟩
  · rw [show 2*b = b+(b-1)+1 by omega,Blocks.size,inside base (by omega),ite_eq_left (by omega)]
  · have mul := Nat.mul_le_mul_left K pos
    rw [Nat.mul_one] at mul
    rw [show 2*b-1 = b-1+b by omega,Nat.mul_add (2*K+3),Nat.add_mul (2*K) 3 b,
      Nat.mul_assoc 2 K b,Nat.mul_succ]
    omega
  intro j lt
  cases j with
  | zero => simp [saved,show 2*b ≠ 1 by omega]
  | succ j => simp [saved,spec b pos (2*b+j) (by omega),Nat.add_comm j (2*b),Nat.add_assoc]

private theorem written_prefix (P : Producer Q X) {t u : ℕ} (le : t ≤ u) :
    P.written t <+: P.written u := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [Producer.written]; exact ih.trans (List.prefix_append ..)

theorem Builds.producer [Alphabet Q] [Alphabet X] (h : M.Builds K plan) :
    ∃ (Y : Type) (_ : Alphabet Y) (P : Producer Y (Blocks.Signal X)),
      P.Prints (Blocks.signal plan) := by
  refine ⟨Cell Q X K,inferInstance,M.machine K plan,1+2*(2*K+3),fun n => ?_⟩
  have cover (n : ℕ) : ∃ b, n+1 < b ∧ b ≤ 2*(n+1) ∧ M.Good K plan b := by
    induction n with
    | zero => exact ⟨2,by decide,by decide,grow h (initial M K plan)⟩
    | succ n ih =>
      obtain ⟨b,lo,hi,ok⟩ := ih
      by_cases lt : n+1+1 < b
      · exact ⟨b,lt,by omega,ok⟩
      exact ⟨2*b,by omega,by omega,grow h ok⟩
  obtain ⟨b,lo,hi,_,_,t,v,time,ready,_⟩ := cover n
  have early : t ≤ (1+2*(2*K+3))*(n+1) := by
    have bound := Nat.mul_le_mul_left (2*K+3) (show b-1 ≤ 2*(n+1) by omega)
    rw [Nat.mul_left_comm] at bound
    rw [Nat.add_mul,Nat.mul_assoc,one_mul]
    omega
  obtain ⟨tail,eq⟩ := written_prefix (M.machine K plan) early
  rw [← eq,ready.2,List.getElem?_append_left (by simp; omega)]
  simp [show n < b-1 by omega]

end Planner

def Plannable (plan : ℕ → ℕ → X) :=
  ∃ (Q : Type) (_ : Alphabet Q) (M : Planner Q X) (K : ℕ), M.Builds K plan

theorem Plannable.chunked {β I : Type} [Alphabet X] [Alphabet I] [Alphabet β]
    {A : Advice Unit β} {plan : ℕ → ℕ → X} (h : Plannable plan)
    (move : X → I → I × Word β) (out : I)
    (correct : ∀ b n, 0 < n → n < 2*b →
      Blocks.bank move plan b n out = A (List.replicate n ())) : A.IsChunked := by
  obtain ⟨_,_,_,_,fast⟩ := h
  obtain ⟨_,_,P,printed⟩ := fast.producer
  exact Blocks.of_producer move plan out correct P printed

end CellularAutomata.Advice.Unary
