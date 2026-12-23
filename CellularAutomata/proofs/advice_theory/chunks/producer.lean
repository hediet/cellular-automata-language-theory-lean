import CellularAutomata.proofs.advice_theory.chunks.autonomous
import CellularAutomata.proofs.advice_theory.chunks.narrow
import CellularAutomata.proofs.advice_theory.chunks.replay.deque
import CellularAutomata.proofs.advice_theory.chunks.replay.relay

/-!
# From an amortized unary producer to the exact clock

A commanded half-line may print one letter or nothing at each step.
Only the cumulative time to print each prefix matters. Buffer the
output with a deque, pausing the producer for one dequeue after every
`K` steps. Inverse substitution removes the whole period at once.
-/

namespace CellularAutomata.Advice.Unary

open Chunks Chunks.Replay MenuTests

structure Producer (Q X : Type) where
  line : Relay Unit Q
  emit : Q → Option X

namespace Producer

variable {Q X : Type} (P : Producer Q X)

def advance (v : ℕ → Q) : ℕ → Q
  | 0 => P.line.step () (v 0) none (v 0) (v 1)
  | j+1 => P.line.step () (v 0) (some (v j)) (v (j+1)) (v (j+2))

def run : ℕ → ℕ → Q
  | 0 => fun _ => P.line.seed
  | t+1 => P.advance (run t)

def written : ℕ → Word X
  | 0 => []
  | t+1 => written t ++ (P.emit (P.run t 0)).toList

def Prints (stream : ℕ → X) :=
  ∃ K : ℕ, ∀ n, (P.written (K*(n+1)))[n]? = some (stream n)

private structure State (Q X : Type) (K : ℕ) where
  core : ℕ → Q
  queue : Word X
  phase : Fin (K+1)
  output : Option X

variable (K : ℕ)

private def step (s : State Q X K) : State Q X K :=
  if h : s.phase.val < K then
    ⟨P.advance s.core,s.queue ++ (P.emit (s.core 0)).toList,⟨s.phase.val+1,by omega⟩,s.output⟩
  else
    ⟨s.core,s.queue.tail,0,s.queue.head?⟩

private def state : ℕ → State Q X K
  | 0 => ⟨fun _ => P.line.seed,[],0,none⟩
  | t+1 => P.step K (state t)

private abbrev Cell (Q X : Type) (K : ℕ) := Q × Deque.Layer X × Fin (K+1) × Option X

private def cell (s : State Q X K) (p : ℕ) : Cell Q X K :=
  (s.core p,Deque.layer s.queue p,s.phase,s.output)

private def op (a : Option X) : Deque.Op X := a.elim .stay Deque.Op.snoc

private theorem op_apply (a : Option X) (v : Word X) :
    (op a).apply v = v ++ a.toList := by cases a <;> simp [op,Deque.Op.apply]

private def relay : Relay Unit (Cell Q X K) where
  seed := (P.line.seed,Deque.blank,0,none)
  step _ root l c r :=
    if h : root.2.2.1.val < K then
      (P.line.step () root.1 (l.map Prod.fst) c.1 r.1,
       (op (P.emit root.1)).localStep (l.map fun z => z.2.1) c.2.1 r.2.1,
       ⟨root.2.2.1.val+1,by omega⟩,root.2.2.2)
    else
      (c.1,Deque.Op.tail.localStep (l.map fun z => z.2.1) c.2.1 r.2.1,0,root.2.1.first)

private def row (w : Word Unit) := cell K (P.state K w.length)

private theorem realized : (P.relay K).Runs (P.row K) := by
  have push (v : Word X) (a : Option X) (p : ℕ) :
      Deque.layer (v ++ a.toList) p =
        (op a).localStep (Deque.left v p) (Deque.layer v p) (Deque.layer v (p+1)) := by
    rw [← op_apply,Deque.Op.spec]
  have pop (v : Word X) (p : ℕ) :
      Deque.layer v.tail p = Deque.Op.tail.localStep
        (Deque.left v p) (Deque.layer v p) (Deque.layer v (p+1)) :=
    Deque.Op.spec v p .tail
  constructor
  · intro p
    simp [row,cell,state,relay]
  · intro w a
    simp only [row,List.length_append,List.length_singleton,state,cell,step,relay]
    split <;> simp [advance,push,pop,Deque.left]
  intro w a p
  simp only [row,List.length_append,List.length_singleton,state,cell,step,relay]
  split <;> simp [advance,push,pop,Deque.left]

variable (stream : ℕ → X)

private def Aligned (n j : ℕ) :=
  let s := P.state K ((K+1)*n+j)
  s.phase.val = j ∧ s.core = P.run (K*n+j) ∧
  P.written (K*n+j) = (List.range n).map stream ++ s.queue

private theorem fill {n : ℕ} (base : P.Aligned K stream n 0) (j : ℕ) (le : j ≤ K) :
    P.Aligned K stream n j := by
  induction j with
  | zero => exact base
  | succ j ih =>
    obtain ⟨phase,core,queue⟩ := ih (by omega)
    have active := phase.trans_lt (show j < K from le)
    unfold Aligned
    rw [← Nat.add_assoc,state,step,dite_eq_left active,← Nat.add_assoc,written,run]
    simp only [phase,core,queue,List.append_assoc,and_self]

private theorem drain (ready : ∀ n, (P.written (K*(n+1)))[n]? = some (stream n))
    (n : ℕ) (base : P.Aligned K stream n 0) :
    P.Aligned K stream (n+1) 0 ∧
      (P.state K ((K+1)*(n+1))).output = some (stream n) := by
  obtain ⟨phase,core,queue⟩ := P.fill K stream base K le_rfl
  let s := P.state K ((K+1)*n+K)
  have head := ready n
  rw [Nat.mul_succ,queue,List.getElem?_append_right (by simp),List.length_map,
    List.length_range,Nat.sub_self] at head
  have front : s.queue.head? = some (stream n) := by rwa [List.head?_eq_getElem?]
  have list : s.queue = stream n :: s.queue.tail := by
    generalize s.queue = q at front ⊢
    cases q <;> simp_all only [List.head?_nil,List.head?_cons,Option.some.injEq,
      reduceCtorEq,List.tail_cons]
  have tick : P.state K ((K+1)*(n+1)) = ⟨s.core,s.queue.tail,0,s.queue.head?⟩ := by
    rw [Nat.mul_succ,← Nat.add_assoc,state,step,dite_eq_right (not_lt_of_ge phase.ge)]
  refine ⟨?_,by rw [tick]; exact front⟩
  simp only [Aligned,Nat.add_zero,tick,Nat.mul_succ K n,queue,List.range_succ,List.map_append,
    List.map_singleton,List.append_assoc]
  exact ⟨rfl,core,congrArg ((List.range n).map stream ++ ·) list⟩

private theorem output (ready : ∀ n, (P.written (K*(n+1)))[n]? = some (stream n))
    (n : ℕ) : (P.state K ((K+1)*(n+1))).output = some (stream n) := by
  have base (j) : P.Aligned K stream j 0 := by
    induction j with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ j ih => exact (P.drain K stream ready j ih).1
  exact (P.drain K stream ready n (base n)).2

variable [Alphabet Q] [Alphabet X] {P stream}

/-- Amortized linear time suffices for exact unary trace time. There
is no bound on the delay between two consecutive output letters. -/
theorem Prints.trace (h : P.Prints stream) :
    ∃ C : CArtTransducer Unit X, ∀ n, C.trace ray n = stream n := by
  obtain ⟨K,ready⟩ := h
  let read (s : Cell Q X K) := s.2.2.2.getD default
  let log (w : Word Unit) := read (P.row K (List.replicate ((K+1)*w.length) ()) 0)
  have tests (a) : Test fun w => log w = a := by
    have test := (P.realized K).test (fun s => decide (read s = a))
    let expand := fun _ : Unit => List.replicate (K+1) ()
    apply (test.flatMap expand).congr
    intro w
    have eq : w.flatMap expand = List.replicate ((K+1)*w.length) () := by
      induction w with
      | nil => simp
      | cons u w ih => rw [List.flatMap_cons,ih,List.length_cons,Nat.mul_succ,
          Nat.add_comm ((K+1)*w.length),List.replicate_add]
    simp only [eq,log,decide_eq_true_eq]
  obtain ⟨C,spec⟩ := trace_of_tests log tests
  refine ⟨C,fun n => ?_⟩
  let w := List.replicate (n+1) ()
  rw [← on_ray C w n (by simp [w]),← show w.length-1 = n by simp [w],spec]
  simp [log,read,w,row,cell,P.output K stream ready]

end Producer

variable {β X Q I : Type} [Alphabet β] [Alphabet X] [Alphabet Q] [Alphabet I]
    {A : Advice Unit β}

theorem Blocks.of_producer (move : X → I → I × Word β) (plan : ℕ → ℕ → X) (out : I)
    (correct : ∀ b n, 0 < n → n < 2*b → bank move plan b n out = A (List.replicate n ()))
    (P : Producer Q (Signal X)) (fast : P.Prints (signal plan)) : A.IsChunked := by
  obtain ⟨C,ok⟩ := fast.trace
  exact chunked move plan (k := 1) out correct C (fun n => by rw [one_mul,ok])

end CellularAutomata.Advice.Unary
