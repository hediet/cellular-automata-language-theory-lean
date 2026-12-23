import CellularAutomata.proofs.uniform_local.packing.reload

/-!
# Saving the completed pages

A mesh pulse coincident with an epoch pulse requests the *next*
boundary. Copy the result when the following pulse arrives, before
overwriting the local cell. The last extra epoch clears the skew;
the scan needs only the entry and storage marks, not a depth counter.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Station.Cursor

variable {σ E X : Type}

abbrev Marked (E : Type) := Option (Option E)

def extract : Tag (Files σ E) × Option E → Option (Marked E)
  | (.entry,_) => some none
  | (.data _,e) => some (some e)
  | _ => none

def display (p : Tags σ E) (u : Line σ E) (s : Bool) (i : σ) :=
  (p.zip ((u s i).map stored)).filterMap extract

def drain : Word (Marked E) → Word E × List (Word E)
  | [] => ([],[])
  | x :: w =>
    let a := drain w
    match x with
    | none => ([],a.1.reverse :: a.2)
    | some e => (e.toList ++ a.1,a.2)

private def record (b : ℕ) (w : Word E) : Word (Marked E) :=
  none :: List.ofFn fun j : Fin b => some w.reverse[j.val]?

private theorem drain_one (b : ℕ) (w : Word E) (size : w.length ≤ b)
    (r : Word (Marked E)) (a : List (Word E)) (empty : drain r = ([],a)) :
    drain (record b w ++ r) = ([],w :: a) := by
  have cells (k : ℕ) (y : Word E) (fit : y.length ≤ k) :
      drain ((List.ofFn fun j : Fin k => some y[j.val]?) ++ r) = (y,a) := by
    induction k generalizing y with
    | zero =>
      obtain rfl := List.eq_nil_of_length_eq_zero (by omega : y.length = 0)
      exact empty
    | succ k ih =>
      rw [List.ofFn_succ,List.cons_append,drain]
      cases y with
      | nil => simpa using ih [] (by simp)
      | cons x y => simp [ih y (by simpa using fit)]
  rw [record,List.cons_append,drain,cells _ _ (by simpa)]
  simp

private theorem marks (v : Word Bool) (G b) (old : Page σ E) (r : Sample G σ E) (s i) :
    (((image v G b old r).map (Prod.map id (fun d => d s i))).filterMap extract) =
      record b (old v s i) := by
  let f := extract ∘ Prod.map (id : Tag (Files σ E) → _) (fun d : Data σ E => d s i)
  have gap (j : ℕ) : (List.replicate j (.gap,fun _ _ => none)).filterMap f = [] := by
    induction j <;> simp_all [List.replicate_succ,f,extract]
  have key (l : List (Fin G)) :
      (l.flatMap fun j => List.replicate (v.length+1) (.gap,fun _ _ => none) ++
        [(site v G r j,fun _ _ => none)]).filterMap f = [] := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons,List.filterMap_append,List.filterMap_append,gap,ih]
      rfl
  have data (l : List (Fin b)) :
      (l.map fun j => (Tag.data (decide (G+j.val = 0)),values v b old j)).filterMap f =
        l.map fun j => some (old v s i).reverse[j.val]? := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.map_cons,List.filterMap_cons,ih]
      rfl
  rw [List.filterMap_map]
  change (image v G b old r).filterMap f = _
  rw [image,row,List.filterMap_append,List.filterMap_cons,key,List.ofFn_eq_map,data,
    record,List.ofFn_eq_map]
  rfl

theorem read_all {G b k : ℕ} {u : Line σ E} (input : Feed G σ E)
    (h : Holds u (storeAt G b (page b input k))) (r : Sample G σ E) (s i) :
    drain (display (tags G b r) u s i) =
      ([],(Fan.prefixes G).map fun v => page b input k v s i) := by
  rw [display,h.contents,List.zip_map_right,join,tape,List.map_flatMap,List.filterMap_flatMap]
  simp only [marks]
  induction Fan.prefixes G with
  | nil => rfl
  | cons v l ih =>
    rw [List.flatMap_cons,List.map_cons]
    exact drain_one b _ (page_size ..) _ _ ih

variable (B m : ℕ)

def pending : ℕ → Bool
  | 0 => false
  | t+1 => (pending t && !pulse B t) || decide (t = m)

private theorem pending_eq (pos : 0 < B) (t : ℕ) :
    pending B m t = true ↔ m < t ∧ t ≤ (m/B+1)*B := by
  have after : m < (m/B+1)*B := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  induction t with
  | zero => simp [pending]
  | succ t ih =>
    simp only [pending,Bool.or_eq_true,Bool.and_eq_true,ih,Bool.not_eq_true',pulse,
      decide_eq_false_iff_not,decide_eq_true_eq]
    have first (h : m < t) (hit : t%B = 0) : (m/B+1)*B ≤ t := by
      have ht := (Nat.dvd_iff_mod_eq_zero.mpr hit)
      obtain ⟨a,rfl⟩ := ht
      rw [Nat.mul_comm] at h ⊢
      exact Nat.mul_le_mul_left _ ((Nat.div_lt_iff_lt_mul pos).mpr h)
    have last (h : t = (m/B+1)*B) : t%B = 0 := by simp [h]
    omega

theorem flash (pos : 0 < B) (k : ℕ) :
    pending B m (k*B) = decide (k = m/B+1) := by
  apply Bool.eq_iff_iff.mpr
  rw [pending_eq B m pos,decide_eq_true_eq,← Nat.div_lt_iff_lt_mul pos]
  exact ⟨fun h => le_antisymm (Nat.le_of_mul_le_mul_right h.2 pos) h.1,
    fun h => by rw [h]; omega⟩

def latch (read : ℕ → X) : ℕ → Bool × Option X
  | 0 => (false,none)
  | j+1 =>
    let prev := latch read j
    (pending B m ((j+1)*B),if prev.1 then some (read j) else prev.2)

theorem latched (pos : 0 < B) (read : ℕ → X) (k : ℕ) :
    latch B m read k = (decide (k = m/B+1),if m/B+1 < k then some (read (m/B+1)) else none) := by
  induction k with
  | zero => simp [latch]
  | succ k ih =>
    rw [latch,ih,flash B m pos]
    simp only [decide_eq_true_eq,Prod.mk.injEq,true_and]
    split
    next eq => simp [eq]
    split <;> split <;> first | rfl | omega

def capture (G b delta : ℕ) (input : Feed G σ E) (s : Bool) (i : σ) (k : ℕ) :=
  let p := fun j => tags G b (input j)
  let groups := play p (span G b) delta
  let output := fun j => display (p j) (groups j) s i
  (latch B m output k).2.map fun w => (drain w).2

theorem capture_eq (pos : 0 < B) {k G b delta : ℕ} (enough : span G b + work G b ≤ delta)
    (time : m/B+1 < k) (input : Feed G σ E) (s i) :
    capture B m G b delta input s i k =
      some ((Fan.prefixes G).map fun v => page b input (m/B+1) v s i) := by
  simp only [capture,latched B m pos,ite_eq_left time,Option.map_some,
    read_all input (played G b delta enough input _)]

end CellularAutomata.UniformLocal.Pace.Packing.Station.Cursor
