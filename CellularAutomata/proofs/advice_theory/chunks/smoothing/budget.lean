import CellularAutomata.proofs.advice_theory.chunks.smoothing.trees

/-!
# A fixed list of trees with directly indexed edit budgets

Each clock is a cumulative upper bound. Its *increment* pays for the
symmetric difference of consecutive trees. The formulas use the sizes of
today's trees, not a sum of the costs of earlier updates.
-/

namespace CellularAutomata.Advice.Smoothing

variable {α β : Type}

structure Meter (α β : Type) where
  point : Point α β
  clock : Word α → ℕ
  rate : ℕ

def ground : Meter α β := ⟨fun _ _ => 0,fun _ => 0,0⟩

namespace Source

variable [DecidableEq β] (m : Source α β)

structure Valid (X : Meter α β) : Prop where
  shape : m.Shape X.point
  limit : ∀ w, X.clock w ≤ X.rate*w.length
  pays : ∀ w a, X.clock w + m.changes X.point w a ≤ X.clock (w ++ [a])

theorem ground_valid : m.Valid ground := by
  have tree (w : Word α) : m.tree ground.point w = {[]} := by
    ext x
    change x ∈ m.tree (fun _ _ => 0) w ↔ _
    rw [m.zero_shape.mem]
    simp
  exact ⟨m.zero_shape,fun _ => Nat.zero_le _,fun w a => by simp [changes,tree];exact le_rfl⟩

def rising (L : Meter α β) (X : Point α β) : Meter α β :=
  let c := 2*(m.capacity*m.speed) + m.capacity
  ⟨X,fun w => c*w.length + 2*L.clock w - m.weight X w,c + 2*L.rate⟩

def falling (U : Meter α β) (X : Point α β) : Meter α β :=
  ⟨X,fun w => 2*U.clock w + m.weight X w,2*U.rate + m.capacity⟩

variable {m} {L U : Meter α β} {X : Point α β}

theorem Valid.rising (lo : m.Valid L) (hx : m.Shape X)
    (sub : ∀ w r, L.point w r ≤ X w r)
    (rise : ∀ w a r, X (w ++ [a]) r ≤ max (L.point (w ++ [a]) r) (X w r + m.speed)) :
    m.Valid (m.rising L X) := by
  refine ⟨hx,fun w => ?_,fun w a => ?_⟩
  · dsimp only [Source.rising]
    rw [Nat.add_mul _ (2*L.rate),Nat.mul_assoc 2 L.rate]
    exact (Nat.sub_le ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (lo.limit w)) _)
  have cost := hx.additions lo.shape w a (sub w) (rise w a)
  have paid := lo.pays w a
  have := m.balance X w a
  have := m.weight_bound X w
  dsimp only [Source.rising]
  rw [List.length_append,List.length_singleton,Nat.mul_succ,Nat.add_mul _ m.capacity]
  unfold changes at *
  omega

theorem Valid.falling (hi : m.Valid U) (hx : m.Shape X)
    (sub : ∀ w r, X w r ≤ U.point w r)
    (keep : ∀ w a r, min (U.point (w ++ [a]) r) (X w r) ≤ X (w ++ [a]) r) :
    m.Valid (m.falling U X) := by
  refine ⟨hx,fun w => ?_,fun w a => ?_⟩
  · dsimp only [Source.falling]
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (hi.limit w)) (m.weight_bound X w)
  have cost := hx.deletions hi.shape w a (sub w) (keep w a)
  have paid := hi.pays w a
  have := m.balance X w a
  dsimp only [Source.falling]
  unfold changes at *
  omega

variable (m)

def split : ℕ → ℕ → Meter α β → Meter α β → List (Meter α β)
  | 0,_,L,U => [L,U]
  | k+1,i,L,U =>
    let H := m.pivot i L.point U.point
    let P := m.gate H U.point
    split k (i+1) L (m.rising L H) ++ split k i (m.falling U P) U

structure Layout (S : List (Meter α β)) (L U : Meter α β) : Prop where
  valid : ∀ X ∈ S, m.Valid X
  lower : L ∈ S
  upper : U ∈ S
  hit : ∀ w r j, m.request w r j ≤ U.point w r → L.point w r ≤ j →
    ∃ X ∈ S, m.request w r j ≤ X.point w r ∧ X.point w r ≤ j

theorem layout {i k : ℕ} (lo : m.Valid L) (hi : m.Valid U)
    (ord : ∀ w r, L.point w r ≤ U.point w r) (h : m.Window i k L.point U.point) :
    m.Layout (m.split k i L U) L U := by
  induction k generalizing i L U with
  | zero =>
    rw [split]
    refine ⟨?_,by simp,by simp,fun w r j top bot => ?_⟩
    · simp [lo,hi]
    by_cases low : m.request w r j ≤ L.point w r
    · exact ⟨L,by simp,low,bot⟩
    by_cases high : U.point w r ≤ j
    · exact ⟨U,by simp,top,high⟩
    obtain ⟨b,a,c,_⟩ := h w r j (by omega) (by omega)
    omega
  | succ k ih =>
    let H := m.pivot i L.point U.point
    let P := m.gate H U.point
    have lh (w r) : L.point w r ≤ H w r := (m.pivot_bounds ..).1
    have hu (w r) : H w r ≤ U.point w r :=
      (m.pivot_bounds ..).2.trans (max_le (ord w r) (min_le_left ..))
    have pu (w r) : P w r ≤ U.point w r := (m.gate_bounds (hu w r)).2
    have sh : m.Shape H := ⟨m.pivot_clip _ lo.shape.clip hi.shape.clip,
      fun w r => (hu w r).trans (hi.shape.bound w r)⟩
    have sp : m.Shape P := ⟨m.gate_clip sh.clip hi.shape.clip,
      fun w r => (pu w r).trans (hi.shape.bound w r)⟩
    have left := ih lo (lo.rising sh lh (m.pivot_step i L.point U.point)) lh h.left
    have right := ih (hi.falling sp pu h.gate_step) hi pu h.right
    rw [split]
    refine ⟨fun X hx => ?_,List.mem_append_left _ left.lower,
      List.mem_append_right _ right.upper,fun w r j top bot => ?_⟩
    · exact (List.mem_append.mp hx).elim (left.valid X) (right.valid X)
    by_cases low : m.request w r j ≤ H w r
    · obtain ⟨X,hX,hit⟩ := left.hit w r j low bot
      exact ⟨X,List.mem_append_left _ hX,hit⟩
    have le : P w r ≤ j := le_of_not_gt fun lt => low (m.lt_gate.mp lt).2
    obtain ⟨X,hX,hit⟩ := right.hit w r j top le
    exact ⟨X,List.mem_append_right _ hX,hit⟩

def points := m.split m.capacity 0 ground (m.rising ground m.outer)

theorem points_layout : m.Layout m.points ground (m.rising ground m.outer) :=
  m.layout m.ground_valid
    (m.ground_valid.rising m.outer_shape (fun _ _ => Nat.zero_le _)
      (fun w a r => le_max_of_le_right (m.outer_step w a r)))
    (fun _ _ => Nat.zero_le _) m.initial

theorem hit (w : Word α) (r : Word β) (j : ℕ) :
    ∃ X ∈ m.points, m.request w r j ≤ X.point w r ∧ X.point w r ≤ j := by
  obtain ⟨z,_,a,b⟩ := m.request_spec w r j
  exact m.points_layout.hit w r j
    ((le_min a b).trans (m.le_request w (MenuLinks.sides r z).1.length_le)) (Nat.zero_le _)

def clock (w : Word α) := m.speed*w.length + (m.points.map fun X => X.clock w).sum

def rate := m.speed + (m.points.map Meter.rate).sum

theorem clock_bound (w : Word α) : m.clock w ≤ m.rate*w.length := by
  have bound (S : List (Meter α β)) (valid : ∀ X ∈ S, m.Valid X) :
      (S.map fun X => X.clock w).sum ≤ (S.map Meter.rate).sum*w.length := by
    induction S with
    | nil => simp
    | cons X S ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add ((valid X (by simp)).limit w)
        (ih fun Y h => valid _ (List.mem_cons_of_mem _ h))
  unfold clock rate
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (bound _ m.points_layout.valid) _

theorem clock_step (w : Word α) (a : α) :
    m.clock w + m.speed ≤ m.clock (w ++ [a]) ∧
    ∀ X ∈ m.points, m.clock w + m.changes X.point w a ≤ m.clock (w ++ [a]) := by
  let total := fun (S : List (Meter α β)) v => (S.map fun X => X.clock v).sum
  have bound (S : List (Meter α β)) (valid : ∀ X ∈ S, m.Valid X) :
      total S w ≤ total S (w ++ [a]) ∧
      ∀ X ∈ S, total S w + m.changes X.point w a ≤ total S (w ++ [a]) := by
    induction S with
    | nil => simp [total]
    | cons X S ih =>
      obtain ⟨le,pay⟩ := ih fun Y h => valid _ (List.mem_cons_of_mem _ h)
      have := (valid X (by simp)).pays w a
      simp only [total,List.map_cons,List.sum_cons] at *
      refine ⟨by omega,fun Y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl|mem
      · omega
      have := pay Y mem
      omega
  obtain ⟨le,pay⟩ := bound _ m.points_layout.valid
  unfold clock
  rw [List.length_append,List.length_singleton,Nat.mul_succ]
  unfold total at le pay
  exact ⟨by omega,fun X h => by have := pay X h;omega⟩

end Source
end CellularAutomata.Advice.Smoothing
