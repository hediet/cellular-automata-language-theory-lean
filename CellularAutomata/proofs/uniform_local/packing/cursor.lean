import CellularAutomata.proofs.uniform_local.packing.exchange
import CellularAutomata.proofs.uniform_local.packing.pages
import Mathlib.Data.List.FinRange

/-!
# A finite receiver for an epoch boundary

The origin is a one-hot depth spread over the taps, not a number in
the state. In reverse padded names, blanking the digits preceding the
first hot bit implements truncation to the referenced prefix. Data
follow the name, newest first, so insertion needs one delay cell.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Station.Cursor

variable {σ E : Type} {G : ℕ}

abbrev Data (σ E : Type) := Bool → σ → Option E
abbrev Input (σ E : Type) := Option Bool ⊕ Data σ E
abbrev Cell (σ E : Type) := (Option Bool × Reading σ E) ⊕ Option E
abbrev Choice (σ E : Type) := (Bool × σ) × Option (Option E)
abbrev Head (σ E : Type) := Bool × Option (Choice σ E)

private def select (r : Reading σ E) : Option (Choice σ E) := do
  let e ← r
  if e.1.1 then some (e.1.2,e.2.map some) else none

def step (s : Head σ E) (x : Input σ E × Cell σ E) : Head σ E × Cell σ E :=
  match x with
  | (.inl u,.inl (v,r)) =>
    let cmd := s.2.or (select r)
    ((s.1 && decide (u = if cmd.isSome then v else none),cmd),x.2)
  | (.inr a,.inr _) =>
    match s with
    | (true,some (i,e)) =>
      let y := a i.1 i.2
      ((true,some (i,e.map fun _ => y)),.inr (e.getD y))
    | _ => (s,x.2)
  | _ => (s,x.2)

def reader : Receiver (Input σ E) (Cell σ E) (Head σ E) := ⟨(true,none),step⟩

def digit (v : Word Bool) (j : Fin G) := v[G-1-j.val]?

variable (v u : Word Bool) (r : Fin G → Reading σ E)

private def point (j : Fin G) : Input σ E × Cell σ E :=
  (.inl (digit u j),.inl (digit v j,r j))

private theorem unchanged (l : List (Fin G)) (s : Head σ E) :
    (sweep step s (l.map (point v u r))).2 =
      l.map fun j => .inl (digit v j,r j) := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih => rw [List.map_cons,sweep,List.map_cons]; exact congrArg (_ :: ·) (ih _)

private theorem before (l : List (Fin G)) (b : Bool)
    (miss : ∀ j ∈ l, ¬ (r j).any (fun e => e.1.1) = true) :
    (sweep step (b,none) (l.map (point v u r))).1 =
      (b && l.all fun j => decide (digit u j = none),none) := by
  induction l generalizing b with
  | nil => simp [sweep]
  | cons j l ih =>
    have off : select (r j) = none := by
      have h := miss j (by simp)
      cases eq : r j <;> simp [select,eq] at h ⊢
      exact h
    specialize ih (b && decide (digit u j = none)) fun i hi => miss i (by simp [hi])
    simpa [sweep,point,step,off,Bool.and_assoc] using ih

private theorem after (l : List (Fin G)) (b : Bool) (z : Choice σ E) :
    (sweep step (b,some z) (l.map (point v u r))).1 =
      (b && l.all fun j => decide (digit u j = digit v j),some z) := by
  induction l generalizing b with
  | nil => simp [sweep]
  | cons j l ih =>
    simpa [sweep,point,step,Bool.and_assoc] using ih (b && decide (digit u j = digit v j))

private theorem same (short : u.length ≤ G) (j : Fin G) (p s : List (Fin G))
    (eq : List.finRange G = p ++ j :: s) :
    ((p.all fun k => decide (digit u k = none)) &&
      (j :: s).all fun k => decide (digit u k = digit v k)) =
      decide (u = v.take (G-j.val)) := by
  have sorted := (List.sortedLT_finRange G).pairwise
  rw [eq,List.pairwise_append,List.pairwise_cons] at sorted
  have small (k) (h : k ∈ p) : k.val < j.val := sorted.2.2 k h j (by simp)
  have big (k) (h : k ∈ j :: s) : j.val ≤ k.val := by
    rcases List.mem_cons.mp h with rfl|t
    · exact le_rfl
    exact Nat.le_of_lt (sorted.2.1.1 k t)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,digit]
  constructor
  · rintro ⟨lo,hi⟩
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take]
    by_cases bound : i < G
    · let k : Fin G := ⟨G-1-i,by omega⟩
      have idx : G-1-k.val = i := by dsimp [k];omega
      have mem := List.mem_finRange k
      rw [eq,List.mem_append] at mem
      rcases mem with l|h
      · have := small k l
        rw [ite_eq_right (by omega)]
        exact idx ▸ lo k l
      have := big k h
      rw [ite_eq_left (by omega)]
      simpa only [idx] using hi k h
    rw [List.getElem?_eq_none_iff.mpr (by omega),ite_eq_right (by omega)]
  rintro rfl
  constructor
  · intro k h
    have := small k h
    rw [List.getElem?_take,ite_eq_right (by omega)]
  intro k h
  have := big k h
  rw [List.getElem?_take,ite_eq_left (by omega)]

def active (s : Head σ E) := if s.1 then s.2 else none

private theorem selected (short : u.length ≤ G) :
    active (sweep step (true,none) ((List.finRange G).map (point v u r))).1 =
      (decode r).bind fun z =>
        if u = v.take (G-z.1.1.val) then some (z.1.2,z.2.map some) else none := by
  let test (j : Fin G) := (r j).any fun e => e.1.1
  rw [decode]
  cases h : (List.finRange G).find? test with
  | none =>
    rw [before v u r _ _ (List.find?_eq_none.mp h)]
    simp [active]
  | some j =>
    obtain ⟨hit,p,s,eq,miss⟩ := List.find?_eq_some_iff_append.mp h
    obtain ⟨e,read,ok⟩ : ∃ e, r j = some e ∧ e.1.1 = true := by
      cases a : r j <;> simp [test,a] at hit ⊢
      exact hit
    have off : ∀ k ∈ p, ¬ test k = true := fun k hk => by simpa using miss k hk
    have key := same v u short j p s eq
    rw [List.all_cons] at key
    rw [eq,List.map_append,sweep_append]
    have choose : select (r j) = some (e.1.2,e.2.map some) := by simp [select,read,ok]
    simp only [before v u r p true off,List.map_cons,sweep,point,step,choose,
      Option.none_or,ite_true,Option.isSome_some,Bool.true_and]
    rw [after]
    simp [active,Bool.and_assoc,key,read]

def store (b : ℕ) (y : ℕ → Option E) : Word (Cell σ E) :=
  List.ofFn fun i : Fin b => .inr (y i.val)

private def insert (e : Option (Option E)) (y : ℕ → Option E) : ℕ → Option E
  | 0 => e.getD (y 0)
  | j+1 => if e.isSome then y j else y (j+1)

private theorem data (b : ℕ) (s : Head σ E) (x : ℕ → Data σ E) (y : ℕ → Option E) :
    (sweep step s (List.ofFn fun j : Fin b => (.inr (x j.val),.inr (y j.val)))).2 =
      store b ((active s).elim y fun d => insert d.2 fun j => x j d.1.1 d.1.2) := by
  induction b generalizing s x y with
  | zero => simp [store,sweep]
  | succ b ih =>
    rw [List.ofFn_succ,sweep]
    dsimp only [Fin.val_succ]
    rw [ih _ (fun j => x (j+1)) (fun j => y (j+1)),store,store,List.ofFn_succ]
    rcases s with ⟨_|_,_|⟨i,_|e⟩⟩ <;> try rfl
    all_goals
      refine congrArg₂ List.cons rfl (congrArg List.ofFn ?_)
      funext j
      dsimp only [Fin.val_succ]
      cases j.val <;> rfl

def cells (b : ℕ) (y : Word E) : Word (Cell σ E) :=
  (List.ofFn fun j : Fin G => Sum.inl (digit v j,r j)) ++ store b (fun i => y.reverse[i]?)

def packet (G b : ℕ) (old : Page σ E) : Word (Input σ E) :=
  (List.ofFn fun j : Fin G => Sum.inl (digit u j)) ++
    List.ofFn fun j : Fin b => Sum.inr (fun pos k => (old u pos k).reverse[j.val]?)

@[simp] theorem cells_size (b : ℕ) (y : Word E) : (cells v r b y).length = G+b := by
  simp [cells,store]

@[simp] theorem packet_size (G b : ℕ) (old : Page σ E) :
    (packet u G b old).length = G+b := by simp [packet]

private theorem buffer (b : ℕ) (y : Word E) (e : Option E) :
    store (σ := σ) b (insert (e.map some) fun j => y.reverse[j]?) =
      store b (fun j => (recent b (y ++ e.toList)).reverse[j]?) := by
  rw [recent,← List.take_reverse,store,store,List.ofFn_inj]
  funext j
  rw [List.getElem?_take,ite_eq_left j.isLt]
  cases e <;> cases j.val <;> simp [insert]

theorem receive (short : u.length ≤ G) (b : ℕ) (old : Page σ E) (y : Word E) :
    reader.receive (packet u G b old) (cells v r b y) =
      cells v r b (match decode r with
        | none => y
        | some (z,e) => if u = v.take (G-z.1.val) then
            recent b (old u z.2.1 z.2.2 ++ e.toList) else y) := by
  rw [Receiver.receive,packet,cells,store,List.zip_append (by simp),sweep_append]
  have zip {n : ℕ} {α β : Type} (f : Fin n → α) (g : Fin n → β) :
      (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i,g i) := by
    simp only [List.ofFn_eq_map,List.zip_map']
  simp only [reader,zip]
  rw [List.ofFn_eq_map (n := G),
    ← show point v u r = fun j => (.inl (digit u j),.inl (digit v j,r j)) from rfl,
    unchanged v u r,
    data b _ (fun i pos k => (old u pos k).reverse[i]?) (fun i => y.reverse[i]?),
    selected v u r short]
  cases dec : decode r with
  | none => simp [cells,List.ofFn_eq_map]
  | some d =>
    obtain ⟨z,e⟩ := d
    by_cases eq : u = v.take (G-z.1.val)
    · simp [eq,buffer,cells,List.ofFn_eq_map]
    simp [eq,cells,List.ofFn_eq_map]

end CellularAutomata.UniformLocal.Pace.Packing.Station.Cursor
