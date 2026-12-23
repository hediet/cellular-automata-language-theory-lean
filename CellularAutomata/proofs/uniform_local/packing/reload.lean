import CellularAutomata.proofs.uniform_local.packing.stride

/-!
# Staggered restarts

The group never receives a simultaneous reset. The same pulse that
delivers a new row at a site replaces that site's quiet receiver.
The right boundary starts the westbound head. At all other sites
the ordinary nearest-neighbour motor is running the entire time.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Station.Cursor

open Shuttle

variable {σ E : Type}

abbrev Node (σ E : Type) :=
  Site (State σ E) (Option (Bool × Input σ E))
    ((Bool × Input σ E) × Input σ E × Head σ E)

abbrev Line (σ E : Type) := Bool → σ → Word (Node σ E)
abbrev Tags (σ E : Type) := Word (Tag (Files σ E))

def stored (p : Node σ E) := save (Receiver.showCell p.1)

def carry (u : Line σ E) (j : ℕ) : Data σ E :=
  fun s i => ((u s i)[j]?).bind stored

def enter (j : ℕ) (last : Bool) (tag : Tag (Files σ E)) (u : Line σ E) : Line σ E :=
  fun s i => (reader.circuit.motor.tick (u s i)).set j
    (load s i (tag,carry u j),if last then some none else none,none)

def wave (u : Line σ E) (p : Tags σ E) : ℕ → Line σ E
  | 0 => u
  | j+1 =>
    if h : j < p.length then enter j (decide (j+1 = p.length)) p[j] (wave u p j)
    else wave u p j

def coast (t : ℕ) (u : Line σ E) : Line σ E :=
  fun s i => reader.circuit.motor.tick^[t] (u s i)

def cycle (delta : ℕ) (p : Tags σ E) (u : Line σ E) :=
  coast (delta-p.length) (wave u p p.length)

structure Holds (u : Line σ E) (a : Word (Data σ E)) : Prop where
  resting : ∀ s i, u s i = quiet ((u s i).map Prod.fst)
  contents : ∀ s i, (u s i).map stored = a.map fun d => d s i

variable {u : Line σ E} {a : Word (Data σ E)} {p : Tags σ E}

private theorem write {old fresh : Word (State σ E)} {j : ℕ} (inside : j < fresh.length)
    (len : old.length = fresh.length) :
    let last := decide (j+1 = fresh.length)
    let x : Node σ E := (fresh[j],if last then some none else none,none)
    (quiet (fresh.take j ++ old.drop j)).set j x =
      if j+1 = fresh.length then Receiver.ready fresh
      else quiet (fresh.take (j+1) ++ old.drop (j+1)) := by
  have has : j < old.length := by omega
  have count : (fresh.take j).length = j := List.length_take_of_le inside.le
  simp only [decide_eq_true_eq]
  rw [List.drop_eq_getElem_cons has,quiet,List.map_append,List.set_append_right _ _ (by simp),
    List.length_map,count,Nat.sub_self,List.map_cons,List.set_cons_zero]
  by_cases atEnd : j+1 = fresh.length
  · have full : fresh.take j ++ [fresh[j]] = fresh := by
      rw [← List.take_succ_eq_append_getElem,atEnd,List.take_length]
    simp only [ite_eq_left atEnd,List.drop_eq_nil_of_le (by omega : old.length ≤ j+1),
      List.map_nil]
    conv => rhs; rw [← full]
    simp only [Receiver.ready,west,quiet,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.reverse_reverse]
  rw [List.take_succ_eq_append_getElem inside]
  simp only [ite_eq_right atEnd,quiet,List.map_append,List.map_cons,List.append_assoc,
    List.singleton_append]

private theorem length_eq (h : Holds u a) (s i) : (u s i).length = a.length := by
  simpa using congrArg List.length (h.contents s i)

private theorem partial_wave (h : Holds u a) (eq : p.length = a.length) (m : ℕ) (le : m ≤ p.length)
    (s : Bool) (i : σ) :
    let fresh := (p.zip a).map (load s i)
    let old := (u s i).map Prod.fst
    wave u p m s i = if m = p.length then Receiver.ready fresh
      else quiet (fresh.take m ++ old.drop m) := by
  have size (s i) : ((p.zip a).map (load s i)).length = p.length := by simp [eq]
  induction m generalizing s i with
  | zero =>
    dsimp only [wave]
    split
    next empty =>
      have len : (u s i).length = 0 := by rw [length_eq h,← eq,← empty]
      rw [List.eq_nil_of_length_eq_zero len,
        List.eq_nil_of_length_eq_zero ((size s i).trans empty.symm)]
      rfl
    simpa using h.resting s i
  | succ j ih =>
    have hit : j < p.length := le
    have old (s i) := ih hit.le s i
    simp only [ite_eq_right hit.ne] at old
    have count (s i) : (((p.zip a).map (load s i)).take j).length = j := by
      rw [List.length_take,size,min_eq_left hit.le]
    have atSite : carry (wave u p j) j = a[j]'(by omega) := by
      funext s i
      have now : (wave u p j s i)[j]? = (u s i)[j]? := by
        rw [old,quiet,List.map_append,List.getElem?_append_right (by simp),
          List.length_map,count,Nat.sub_self,List.getElem?_map,List.getElem?_drop,Nat.add_zero]
        have orig := congrArg (fun x => x[j]?) (h.resting s i)
        simpa only [quiet,List.getElem?_map] using orig.symm
      have val := congrArg (fun x => x[j]?) (h.contents s i)
      simp only [List.getElem?_map,List.getElem?_eq_getElem (by omega : j < a.length)] at val
      rw [carry,now]
      cases t : (u s i)[j]? <;> simp [t] at val ⊢
      assumption
    let fresh := (p.zip a).map (load s i)
    have lt : j < fresh.length := by rw [size]; exact hit
    have picked : fresh[j] = load s i (p[j],a[j]'(by omega)) := by simp [fresh]
    dsimp only
    rw [wave,dite_eq_left hit,enter,atSite,old,stopped,← picked]
    have change := write (old := (u s i).map Prod.fst) lt
      (by rw [List.length_map,length_eq h,size,eq])
    rwa [show fresh.length = p.length from size s i] at change

theorem mounted (h : Holds u a) (eq : p.length = a.length) (s i) :
    wave u p p.length s i = Receiver.ready ((p.zip a).map (load s i)) := by
  simpa using partial_wave h eq p.length le_rfl s i

theorem update {G b k delta : ℕ} (enough : span G b + work G b ≤ delta) (input : Feed G σ E)
    (h : Holds u (storeAt G b (page b input k))) :
    Holds (cycle delta (tags G b (input k)) u) (storeAt G b (page b input (k+1))) := by
  have len : (tags G b (input k)).length = span G b := by simp [tags,span_eq]
  have same : (tags G b (input k)).length = (storeAt G b (page b input k)).length := by
    simp [len,storeAt,span_eq]
  have row (s i) :
      cycle delta (tags G b (input k)) u s i =
        run (delta-span G b) (tape G b (page b input k) (input k)) s i := by
    rw [cycle,coast,mounted h same,join,len]
    rfl
  constructor
  · intro s i
    obtain ⟨w,done,_⟩ := finished G b input k (delta-span G b) (by omega) s i
    rw [row,done]
    simp [quiet,Function.comp_def]
  intro s i
  obtain ⟨w,done,out⟩ := finished G b input k (delta-span G b) (by omega) s i
  rw [row,done]
  have proj : (quiet w).map (stored (σ := σ) (E := E)) = (w.map Receiver.showCell).map save := by
    simp [quiet,stored,Function.comp_def]
  rw [proj,out,storeAt,List.map_map]
  simp only [List.map_flatMap,saved,tape,image,row_map,Function.comp_def]

def fresh (n : ℕ) : Line σ E := fun _ _ => quiet (List.replicate n (none,none))

def play (p : ℕ → Tags σ E) (n delta : ℕ) : ℕ → Line σ E
  | 0 => fresh n
  | k+1 => cycle delta (p k) (play p n delta k)

theorem played (G b delta : ℕ) (enough : span G b + work G b ≤ delta)
    (input : Feed G σ E) (k : ℕ) :
    Holds (play (fun j => tags G b (input j)) (span G b) delta k)
      (storeAt G b (page b input k)) := by
  induction k with
  | zero =>
    rw [blank,play]
    constructor <;> intros <;> simp [fresh,quiet,stored,Receiver.showCell,save]
  | succ k ih => exact update enough input ih

end CellularAutomata.UniformLocal.Pace.Packing.Station.Cursor
