import CellularAutomata.proofs.advice_theory.chunks.producer
import CellularAutomata.proofs.advice_theory.chunks.converse

/-!
# Playing long suffix edges directly

Each edge names a parent in the old archive and carries a word. Each
new archive cell either copies an old cell or saves a nonempty prefix
of the edge. Play the edge backwards from its deadline in pieces of
size `R`, possibly short at the *beginning*. Only overlapping edges
need different lanes.

The delicate case is a parent saved at an intervening deadline. At
the child's starting time the parent is not archived yet. Its own
lane is live, however, and has already reached the named milestone.
-/

namespace CellularAutomata.Advice.Unary

open MenuLinks

structure Edges (I β : Type) where
  parent : ℕ → I
  label : ℕ → Word β
  save : ℕ → I → I ⊕ ℕ

namespace Edges

variable {I J β : Type} (e : Edges I β)

def archive : ℕ → I → Word β
  | 0,_ => []
  | t+1,i => match e.save (t+1) i with
    | .inl j => archive t j
    | .inr l => archive t (e.parent (t+1)) ++ (e.label (t+1)).take l

def stem (n : ℕ) := e.archive (n-1) (e.parent n)
def answer (n : ℕ) := e.stem n ++ e.label n

structure Valid : Prop where
  length : ∀ n, 0 < n → (e.answer n).length = n
  positive : ∀ n, 0 < n → 0 < (e.label n).length
  proper : ∀ n, 0 < n → ∀ i l, e.save n i = .inr l → 0 < l ∧ l ≤ (e.label n).length

variable (R : ℕ)

def amount (t n : ℕ) := (e.label n).length - R*(n-t)
abbrev Live (t n : ℕ) := t ≤ n ∧ R*(n-t) < (e.label n).length
def Width (W : ℕ) := ∀ p (s : Finset ℕ), (∀ n ∈ s, e.Live R p n) → s.card ≤ W

def Colors (N : ℕ) (f : ℕ → J) :=
  ∀ t n m, n ≤ N → m ≤ N → e.Live R t n → e.Live R t m → f n = f m → n = m

variable {e R} {W N p t n m : ℕ}

private theorem later (h : e.Live R p n) (le : p ≤ t) (lt : t ≤ n) : e.Live R t n :=
  ⟨lt,lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h.2⟩

/-- Only the subset of busy colors is used to choose a lane. -/
def free (busy : Finset (Fin (W+1))) : Fin (W+1) :=
  if h : (Finset.univ \ busy).Nonempty then (Finset.univ \ busy).min' h else 0

def paint (e : Edges I β) (R W N : ℕ) : ℕ → ℕ → Fin (W+1)
  | 0,_ => 0
  | k+1,i =>
    let a := N-k
    let f := paint e R W N k
    if i = a then free (((Finset.Ioc a N).filter fun j => e.Live R a j).image f) else f i

def coloring (e : Edges I β) (R W N : ℕ) := e.paint R W N (N+1)

theorem colors (h : e.Width R W) (N : ℕ) : e.Colors R N (e.coloring R W N) := by
  suffices ∀ k ≤ N+1, let f := e.paint R W N k
                      ∀ i j, N < i+k → i < j → j ≤ N → e.Live R i j → f i ≠ f j by
    have ok := this (N+1) le_rfl
    intro t n m hn hm ln lm eq
    rcases lt_trichotomy n m with lt|rfl|lt
    · exact (ok n m (by omega) lt hm (later lm ln.1 lt.le) eq).elim
    · rfl
    exact (ok m n (by omega) lt hn (later ln lm.1 lt.le) eq.symm).elim
  intro k le
  induction k with
  | zero => intros; omega
  | succ k ih =>
    let f := e.paint R W N k
    let a := N-k
    let s := (Finset.Ioc a N).filter fun j => e.Live R a j
    have few : (s.image f).card < (Finset.univ : Finset (Fin (W+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans (h a s fun _ hj =>
        (Finset.mem_filter.mp hj).2))
    have unused : free (s.image f) ∉ s.image f := by
      obtain ⟨v,mem,out⟩ := Finset.exists_mem_notMem_of_card_lt_card few
      have ne : (Finset.univ \ s.image f).Nonempty := ⟨v,Finset.mem_sdiff.mpr ⟨mem,out⟩⟩
      rw [free,dite_eq_left ne]
      exact (Finset.mem_sdiff.mp (Finset.min'_mem _ ne)).2
    dsimp only
    intro i j lo lt hi active
    simp only [paint,ite_eq_right (show j ≠ N-k by omega)]
    split
    next eq =>
      subst i
      intro same
      apply unused
      rw [same]
      exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt,hi⟩,active⟩)
    exact ih (by omega) _ _ (by omega) lt hi active

inductive Slot (I J : Type)
  | out
  | old (i : I)
  | lane (j : J) (cap : Option I)
  deriving Inhabited, DecidableEq, Fintype

variable (e R) (f : ℕ → J)

def limit (n : ℕ) : Option I → ℕ
  | none => (e.label n).length
  | some i => (e.save n i).elim (fun _ => (e.label n).length) id

def segment (t n : ℕ) (i : Option I) :=
  ((e.label n).take (e.limit n i)).take (e.amount R t n)

def source (t : ℕ) : ℕ → I → Slot I J
  | 0,i => .old i
  | k+1,i =>
    if k < t then .old i else
    match e.save (k+1) i with
    | .inl j => source t k j
    | .inr _ => .lane (f (k+1)) (some i)

private theorem stride (t n : ℕ) :
    e.amount R t n ≤ e.amount R (t+1) n ∧ e.amount R (t+1) n ≤ e.amount R t n + R := by
  have a := Nat.mul_le_mul_left R (show n-(t+1) ≤ n-t by omega)
  have b := Nat.mul_le_mul_left R (show n-t ≤ n-(t+1)+1 by omega)
  rw [Nat.mul_succ] at b
  unfold amount; omega

def appendage (t n : ℕ) (i : Option I) : Piece β R :=
  ⟨(e.segment R (t+1) n i).drop (e.amount R t n),by
    have := e.stride R t n
    simp only [segment,List.length_drop,List.length_take]
    omega⟩

def edit (t n : ℕ) (i : Option I) : Slot I J × Piece β R :=
  (if e.amount R t n = 0 then e.source f t (n-1) (e.parent n) else .lane (f n) i,
   e.appendage R t n i)

variable (N : ℕ) [DecidableEq J]

def resident (t : ℕ) (j : J) : Option ℕ :=
  ((Finset.range (N+1)).filter fun n => e.Live R t n ∧ f n = j).min

def command (t : ℕ) : Move (Slot I J) β R
  | .out => e.edit R f t (t+1) none
  | .old i => match e.save (t+1) i with
    | .inl j => (.old j,⟨[],by simp⟩)
    | .inr _ => e.edit R f t (t+1) (some i)
  | .lane j i =>
    match e.resident R f N (t+1) j with
    | some n => e.edit R f t n i
    | none => (.out,⟨[],by simp⟩)

def Correct (t : ℕ) (v : Slot I J → Word β) :=
  (∀ i, v (.old i) = e.archive t i) ∧
  ∀ n, n ≤ N → e.Live R t n → ∀ i,
    v (.lane (f n) i) = e.stem n ++ e.segment R t n i

variable {e R f N} {v : Slot I J → Word β}

private theorem depth (ok : e.Valid) (pos : 0 < n) :
    (e.stem n).length + (e.label n).length = n := by
  rw [← List.length_append]
  exact ok.length n pos

omit [DecidableEq J] in
private theorem saved (ok : e.Valid) (pos : 0 < R) (row : e.Correct R f N t v)
    (le : t ≤ m) (endAt : m ≤ N) (i : I)
    (early : (e.archive m i).length + R*(m-t) ≤ m) :
    v (e.source f t m i) = e.archive m i := by
  induction m generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact row.1 i
  | succ m ih =>
    rw [source]
    split
    next last =>
      rw [show m+1 = t by omega]
      exact row.1 i
    next active =>
      rw [archive] at early ⊢
      cases h : e.save (m+1) i with
      | inl j =>
        simp only [h] at early ⊢
        rw [show m+1-t = m-t+1 by omega,Nat.mul_succ] at early
        exact ih (by omega) (by omega) j (by omega)
      | inr l =>
        obtain ⟨p,fit⟩ := ok.proper (m+1) (by omega) _ _ h
        have len := depth ok (n := m+1) (by omega)
        simp only [h,List.length_append,List.length_take,min_eq_left fit] at early
        change (e.stem (m+1)).length + l + R*(m+1-t) ≤ m+1 at early
        have room : l ≤ e.amount R t (m+1) := by unfold amount; omega
        have live : e.Live R t (m+1) := ⟨le,by omega⟩
        simp only [h,row.2 _ endAt live,segment,limit,Sum.elim_inr,id_eq,List.take_take,
          min_eq_right room]
        rfl

omit [DecidableEq J] in
private theorem edited (ok : e.Valid) (pos : 0 < R) (row : e.Correct R f N t v)
    (endAt : n ≤ N) (live : e.Live R (t+1) n) (i : Option I) :
    let a := e.edit R f t n i
    v a.1 ++ a.2.val = e.stem n ++ e.segment R (t+1) n i := by
  obtain ⟨time,work⟩ := live
  have prev : v (e.edit R f t n i).1 = e.stem n ++ e.segment R t n i := by
    simp only [edit]
    split
    next h =>
      have len := depth ok (show 0 < n by omega)
      have due : (e.stem n).length + R*(n-1-t) ≤ n-1 := by
        rw [show n-1-t = n-(t+1) by omega]; omega
      rw [saved ok pos row (by omega) (by omega) _ due,segment,h,List.take_zero,List.append_nil]
      rfl
    next h =>
      exact row.2 n endAt ⟨by omega,by unfold amount at h; omega⟩ i
  dsimp only
  rw [prev,List.append_assoc]
  apply congrArg (_ ++ ·)
  have part := List.take_append_drop (e.amount R t n) (e.segment R (t+1) n i)
  rw [segment,List.take_take,min_eq_left (e.stride R t n).1] at part
  exact part

omit [DecidableEq J] in
theorem start (ok : e.Valid) (pos : 0 < R) (empty : e.label 0 = []) :
    e.Correct R f N 0 (fun _ => []) := by
  refine ⟨fun _ => rfl,fun n _ live => ?_⟩
  obtain ⟨_,work⟩ := live
  cases n with
  | zero => simp [empty] at work
  | succ n =>
    rw [Nat.sub_zero] at work
    have := depth ok (n := n+1) (by omega)
    have b := Nat.le_mul_of_pos_left (n+1) pos
    omega

theorem advance (ok : e.Valid) (pos : 0 < R) (col : e.Colors R N f) (row : e.Correct R f N t v)
    (more : t < N) :
    let next := MenuLinks.update v (e.command R f N t)
    e.Correct R f N (t+1) next ∧ next .out = e.answer (t+1) := by
  have live : e.Live R (t+1) (t+1) := ⟨le_rfl,by simpa using ok.positive _ (Nat.succ_pos t)⟩
  have endEdit := edited ok pos row (n := t+1) more live
  refine ⟨⟨fun i => ?_,fun n bound active i => ?_⟩,?_⟩
  · simp only [MenuLinks.update,command,archive]
    cases h : e.save (t+1) i with
    | inl j => simp [row.1]
    | inr l =>
      have fit := (ok.proper _ (Nat.succ_pos _) _ _ h).2
      simpa [stem,segment,amount,limit,h,List.take_take,min_eq_right fit] using endEdit (some i)
  · have same : ((Finset.range (N+1)).filter fun k =>
        e.Live R (t+1) k ∧ f k = f n) = {n} := by
      ext k
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
      exact ⟨fun a => col _ k n (by omega) bound a.2.1 active a.2.2,
        by rintro rfl; exact ⟨by omega,active,rfl⟩⟩
    have here : e.resident R f N (t+1) (f n) = some n := by
      rw [resident,same,Finset.min_singleton]; rfl
    simpa only [MenuLinks.update,command,here] using edited ok pos row bound active i
  · simpa [MenuLinks.update,command,segment,amount,limit,answer] using endEdit none

def plan (e : Edges I β) (R : ℕ) (paint : ℕ → ℕ → J) (b n : ℕ) :=
  e.command R (paint b) (2*b-1) (n-1)

def move (a : Move (Slot I J) β R) (i : Slot I J) : Slot I J × Word β :=
  ((a i).1,(a i).2.val)

variable {paint : ℕ → ℕ → J}

theorem playback (ok : e.Valid) (pos : 0 < R) (empty : e.label 0 = [])
    (col : ∀ b, e.Colors R (2*b-1) (paint b)) (b n : ℕ) (hn : 0 < n) (bound : n < 2*b) :
    Blocks.bank move (e.plan R paint) b n .out = e.answer n := by
  let v := Blocks.bank move (e.plan R paint) b
  have all (k : ℕ) (le : k < 2*b) : e.Correct R (paint b) (2*b-1) k (v k) := by
    induction k with
    | zero => exact start ok pos empty
    | succ k ih => exact (advance ok pos (col b) (ih (by omega)) (by omega)).1
  cases n with
  | zero => omega
  | succ n => exact (advance ok pos (col b) (all n (by omega)) (by omega)).2

attribute [local instance] pieceAlphabet

theorem of_producer [Alphabet I] [Alphabet β] [Fintype J] [Inhabited J] {A : Advice Unit β}
    (ok : e.Valid) (pos : 0 < R) (empty : e.label 0 = [])
    (correct : ∀ n, 0 < n → e.answer n = A (List.replicate n ()))
    (col : ∀ b, e.Colors R (2*b-1) (paint b)) {Q : Type} [Alphabet Q]
    (P : Producer Q (Blocks.Signal (Move (Slot I J) β R)))
    (fast : P.Prints (Blocks.signal (e.plan R paint))) : A.IsChunked :=
  Blocks.of_producer move (e.plan R paint) .out
    (fun b n hn lt => (playback ok pos empty col b n hn lt).trans (correct n hn)) P fast

end Edges
end CellularAutomata.Advice.Unary
