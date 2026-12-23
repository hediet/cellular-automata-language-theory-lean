import CellularAutomata.proofs.advice_theory.chunks.deck

/-!
# Reverse sweep of the command tape

One stack per color holds the still unpaid groups. A separate pointer
per stack follows only copy instructions, stopping at the first save.
The stack just loaded is assigned its color before the older pointers
are advanced. Its own pointer skips that advance.
-/

namespace CellularAutomata.Advice.Unary.Edges

open MenuLinks

variable {I β : Type} {R W N n t : ℕ}

abbrev Pointer (I : Type) (W : ℕ) := Slot I (Color W)
abbrev Instruction (I β : Type) (R W : ℕ) := Move (Pointer I W) β R
abbrev Stacks (I β : Type) (R W : ℕ) := Color W → List (Card I β R)

def follow (h : Header I) (a : Color W) : Pointer I W → Pointer I W
  | .old i => (h.2 i).elim (.lane a (some i)) .old
  | other => other

def lane (q : Stacks I β R W) : Color W :=
  free (Finset.univ.filter fun j => (q j).head?.isSome)

def load (q : Stacks I β R W) (cards : List (Card I β R)) (j : Color W) :=
  if j = lane q then cards else q j

def resolve (a : Color W) (h : Header I) (v : Color W → Pointer I W) (j : Color W) :=
  if j = a then .old h.1 else follow h a (v j)

def fetch (top : Color W → Option (Card I β R)) (more : Color W → Bool)
    (v : Color W → Pointer I W) (j : Color W) (i : Option I) : Pointer I W × Piece β R :=
  match top j with
  | none => (.out,⟨[],by simp⟩)
  | some g => (if more j then .lane j i else v j,g i)

def issue (a : Color W) (h : Header I) (v : Color W → Pointer I W)
    (top : Color W → Option (Card I β R)) (more : Color W → Bool) :
    Instruction I β R W
  | .out => fetch top more v a none
  | .old i => (h.2 i).elim (fetch top more v a (some i)) fun j => (.old j,⟨[],by simp⟩)
  | .lane j i => fetch top more v j i

def print (a : Color W) (h : Header I) (v : Color W → Pointer I W) (q : Stacks I β R W) :=
  issue a h v (fun j => (q j).head?) (fun j => (q j).tail.head?.isSome)

structure Dealer (I β : Type) (R W : ℕ) where
  cards : List (Card I β R)
  queue : Stacks I β R W
  name : Color W → Pointer I W
  out : List (Instruction I β R W)

namespace Dealer

def initial : Dealer I β R W := ⟨[],fun _ => [],fun _ => .out,[]⟩

def step (d : Dealer I β R W) : Token I β R → Dealer I β R W
  | .inl c => {d with cards := c :: d.cards}
  | .inr h =>
    let a := lane d.queue
    let v := resolve a h d.name
    let q := load d.queue d.cards
    ⟨[],fun j => (q j).tail,v,print a h v q :: d.out⟩

variable {e : Edges I β} {f : ℕ → Color W}

private theorem chase (e : Edges I β) (f : ℕ → Color W) (lt : t < n) (i : I) :
    follow (e.header (t+1)) (f (t+1)) (e.source f (t+1) n i) = e.source f t n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [source,source,ite_eq_right (by omega : ¬n < t)]
    by_cases hit : n = t
    · subst n
      rw [ite_eq_left (Nat.lt_succ_self _)]
      cases h : e.save (t+1) i with
      | inr => simp [follow,header,h]
      | inl j =>
        have now : e.source f t t j = .old j := by
          cases t <;> simp [source]
        simp [follow,header,h,now]
    rw [ite_eq_right (by omega : ¬n < t+1)]
    cases e.save (n+1) i with
    | inr => rfl
    | inl j => exact ih (by omega) _

private def Ready (e : Edges I β) (R : ℕ) (f : ℕ → Color W) (N t : ℕ)
    (q : Stacks I β R W) (v : Color W → Pointer I W) :=
  (∀ n, t < n → n ≤ N → e.Live R t n →
    q (f n) = e.deck R n t ∧ v (f n) = e.source f t (n-1) (e.parent n)) ∧
  ∀ j, q j ≠ [] → ∃ n, t < n ∧ n ≤ N ∧ e.Live R t n ∧ f n = j

private def Present (e : Edges I β) (R : ℕ) (f : ℕ → Color W) (N t : ℕ)
    (q : Stacks I β R W) (v : Color W → Pointer I W) :=
  (∀ n, n ≤ N → e.Live R (t+1) n →
    q (f n) = e.appendage R t n :: e.deck R n t ∧
    v (f n) = e.source f t (n-1) (e.parent n)) ∧
  ∀ j, q j ≠ [] → ∃ n, n ≤ N ∧ e.Live R (t+1) n ∧ f n = j

variable {q : Stacks I β R W} {v : Color W → Pointer I W}
    (ok : e.Valid) (pos : 0 < R) (col : e.Colors R N f)

include ok pos in
private theorem choose (le : t ≤ N) (h : Ready e R (e.coloring R W N) N t q v) :
    lane q = e.coloring R W N t := by
  rw [coloring_at e R W le,lane]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_Ioc,
    List.isSome_head?]
  constructor
  · intro has
    obtain ⟨n,lt,hi,on,rfl⟩ := h.2 j (by simpa using has)
    exact ⟨n,⟨⟨lt,hi⟩,on⟩,rfl⟩
  rintro ⟨n,⟨⟨lt,hi⟩,on⟩,rfl⟩
  rw [(h.1 _ lt hi on).1]
  have ne : e.deck R n t ≠ [] := by
    rw [Ne,deck_empty ok pos (by omega),amount]
    have := on.2
    omega
  simpa using ne

include ok col in
private theorem install (le : t+1 ≤ N) (h : Ready e R f N (t+1) q v) (a : lane q = f (t+1)) :
    Present e R f N t (load q (e.deck R (t+1) (t+1)))
      (resolve (lane q) (e.header (t+1)) v) := by
  have now : e.Live R (t+1) (t+1) := ⟨le_rfl,by simpa using ok.positive _ (Nat.succ_pos t)⟩
  constructor
  · intro n hi active
    simp only [load,resolve,a]
    by_cases eq : f n = f (t+1)
    · have same := col _ _ _ hi le active now eq
      subst n
      rw [ite_eq_left rfl,ite_eq_left rfl,deck,ite_eq_left now.2]
      cases t <;> simp [source,header]
    have lt : t+1 < n := lt_of_le_of_ne active.1 (fun e => eq (congrArg f e.symm))
    obtain ⟨stack,name⟩ := h.1 n lt hi active
    rw [ite_eq_right eq,ite_eq_right eq,stack,name,deck,ite_eq_left active.2,chase _ _ (by omega)]
    exact ⟨rfl,rfl⟩
  intro j has
  by_cases eq : j = f (t+1)
  · exact ⟨_,le,now,eq.symm⟩
  obtain ⟨n,_,hi,on,named⟩ := h.2 j (by simpa [load,a,eq] using has)
  exact ⟨n,hi,on,named⟩

include ok pos in
private theorem unpaid (h : Present e R f N t q v) :
    Ready e R f N t (fun j => (q j).tail) v := by
  constructor
  · intro n lt hi on
    have le := Nat.mul_le_mul_left R (show n-(t+1) ≤ n-t by omega)
    obtain ⟨stack,name⟩ := h.1 n hi ⟨lt,le.trans_lt on.2⟩
    exact ⟨congrArg List.tail stack,name⟩
  intro j ne
  change (q j).tail ≠ [] at ne
  obtain ⟨n,hi,live,rfl⟩ := h.2 j (fun empty => ne (congrArg List.tail empty))
  have lt := live.1
  rw [(h.1 n hi live).1,List.tail_cons,Ne,deck_empty ok pos (by omega),amount] at ne
  exact ⟨n,lt,hi,⟨by omega,by omega⟩,rfl⟩

include ok pos col in
private theorem printed (le : t+1 ≤ N) (h : Present e R f N t q v) :
    print (f (t+1)) (e.header (t+1)) v q = e.command R f N t := by
  let read := fetch (fun j => (q j).head?) (fun j => (q j).tail.head?.isSome) v
  have atLane (n) (hi : n ≤ N) (active : e.Live R (t+1) n) (i : Option I) :
      read (f n) i = e.edit R f t n i := by
    obtain ⟨stack,name⟩ := h.1 n hi active
    have hn := active.1
    by_cases empty : e.deck R n t = []
    · have z := (deck_empty ok pos (by omega)).mp empty
      simp [read,fetch,stack,empty,name,edit,z]
    have z := mt (deck_empty ok pos (by omega)).mpr empty
    simp [read,fetch,stack,empty,edit,z]
  have won := atLane (t+1) le ⟨le_rfl,by simpa using ok.positive _ (Nat.succ_pos t)⟩
  funext x
  cases x with
  | out => exact won none
  | old i =>
    simp only [print,issue,command,header]
    cases e.save (t+1) i with
    | inl => rfl
    | inr => exact won (some i)
  | lane j i =>
    let jobs := (Finset.range (N+1)).filter fun n => e.Live R (t+1) n ∧ f n = j
    change read j i = match jobs.min with
      | some n => e.edit R f t n i
      | none => (.out,⟨[],by simp⟩)
    by_cases busy : ∃ n, n ≤ N ∧ e.Live R (t+1) n ∧ f n = j
    · obtain ⟨n,hi,live,rfl⟩ := busy
      have one : jobs = {n} := by
        ext m
        simp only [jobs,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
        exact ⟨fun z => col _ _ _ (by omega) hi z.2.1 live z.2.2,
          by rintro rfl; exact ⟨by omega,live,rfl⟩⟩
      rw [one,Finset.min_singleton]
      exact atLane n hi live i
    have noneLeft : jobs = ∅ := by
      ext n
      simp only [jobs,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
      exact fun z => busy ⟨n,by omega,z.2⟩
    have empty := not_not.mp (mt (h.2 j) busy)
    simp [read,fetch,noneLeft,empty]

private theorem pile (d : Dealer I β R W) (l : List (Card I β R)) :
    (l.map Sum.inl).foldl step d = {d with cards := l.reverse ++ d.cards} := by
  induction l generalizing d with
  | nil => simp
  | cons c l ih => simp [ih,step]

include ok pos in
theorem run (width : e.Width R W) (N : ℕ) :
    ((e.script R N).foldl step (initial (W := W))).out =
      (List.range N).map (e.command R (e.coloring R W N) N) := by
  let f := e.coloring R W N
  have sweep (t) (le : t ≤ N) (d : Dealer I β R W) (empty : d.cards = [])
      (ready : Ready e R f N t d.queue d.name) :
      ((e.script R t).foldl step d).out = (List.range t).map (e.command R f N) ++ d.out := by
    induction t generalizing d with
    | zero => simp [script]
    | succ t ih =>
      let a := lane d.queue
      let h := e.header (t+1)
      let v := resolve a h d.name
      let q := load d.queue (e.deck R (t+1) (t+1))
      have picked : a = f (t+1) := choose ok pos le ready
      have all : Present e R f N t q v := install ok (colors width N) le ready picked
      have cmd : print a h v q = e.command R f N t :=
        (congrArg (fun j => print j h v q) picked).trans (printed ok pos (colors width N) le all)
      let next : Dealer I β R W := ⟨[],fun j => (q j).tail,v,print a h v q :: d.out⟩
      have loadOne : (e.record R (t+1)).foldl step d = next := by
        rw [record,List.foldl_append,pile,List.reverse_reverse,empty,List.append_nil]
        rfl
      rw [script,List.foldl_append,loadOne,ih (by omega) next rfl (unpaid ok pos all),
        List.range_succ,List.map_append,List.map_singleton,List.append_assoc]
      simp only [next,cmd,List.singleton_append]
  simpa [initial] using sweep N le_rfl initial rfl
    ⟨fun n lt hi => by omega,fun _ ne => False.elim (ne rfl)⟩

end Dealer
end CellularAutomata.Advice.Unary.Edges
