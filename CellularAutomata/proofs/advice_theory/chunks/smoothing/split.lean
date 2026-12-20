import CellularAutomata.proofs.advice_theory.chunks.smoothing.demand

/-!
# Splitting a moving interval without feedback

`pivot` chases the largest available rank. `gate` is the first request
strictly above the pivot, capped by the upper endpoint. Each of the two
remaining intervals needs one fewer rank; the pivot has controlled growth
and the gate has controlled loss. All depths commute with clipping the path.
-/

namespace CellularAutomata.Advice.Smoothing

variable {α β : Type}

/-- Choose a restart, then respect every subsequent ceiling. Both
quantifiers range over positions in the current input, not histories. -/
def chase (B : ℕ) (L Q : Point α β) : Point α β := fun w r =>
  let cuts := Finset.range (w.length+1)
  have live : cuts.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  cuts.sup' live fun i => cuts.inf' live fun j =>
    if i < j then Q (w.take j) r + B*(w.length-j) else L (w.take i) r + B*(w.length-i)

theorem le_chase {B d : ℕ} {L Q : Point α β} {w : Word α} {r : Word β} :
    d ≤ chase B L Q w r ↔ ∃ i ≤ w.length, d ≤ L (w.take i) r + B*(w.length-i) ∧
      ∀ j, i < j → j ≤ w.length → d ≤ Q (w.take j) r + B*(w.length-j) := by
  simp only [chase,Finset.le_sup'_iff,Finset.le_inf'_iff,Finset.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,by simpa using h i hi,fun j lt le => by simpa [lt] using h j le⟩
  rintro ⟨i,hi,lo,hi'⟩
  refine ⟨i,hi,fun j hj => ?_⟩
  split
  · exact hi' _ ‹_› hj
  exact lo

theorem chase_nil (B : ℕ) (L Q : Point α β) (r : Word β) : chase B L Q [] r = L [] r := by
  apply eq_of_forall_le_iff
  simp [le_chase]

theorem chase_step (B : ℕ) (L Q : Point α β) (w : Word α) (a : α) (r : Word β) :
    chase B L Q (w ++ [a]) r =
      max (L (w ++ [a]) r) (min (Q (w ++ [a]) r) (chase B L Q w r+B)) := by
  have old (X : Point α β) (i) (hi : i ≤ w.length) :
      X ((w ++ [a]).take i) r + B*((w ++ [a]).length-i) =
      X (w.take i) r + B*(w.length-i) + B := by
    rw [List.take_append_of_le_length hi,List.length_append,List.length_singleton,
      show w.length+1-i = w.length-i+1 by omega,Nat.mul_succ,Nat.add_assoc]
  have len : (w ++ [a]).length = w.length+1 := by simp
  apply eq_of_forall_le_iff
  intro d
  rw [le_chase,le_max_iff,le_min_iff,← Nat.sub_le_iff_le_add,le_chase]
  constructor
  · rintro ⟨i,hi,start,cap⟩
    rcases hi.eq_or_lt with eq|lt
    · left
      simpa only [eq,List.take_length,Nat.sub_self,Nat.mul_zero,Nat.add_zero] using start
    have before : i ≤ w.length := by omega
    refine .inr ⟨?_,i,before,?_,fun j ij hj => ?_⟩
    · simpa only [List.take_length,Nat.sub_self,Nat.mul_zero,Nat.add_zero] using cap _ lt le_rfl
    · rw [old L i before] at start
      omega
    have h := cap j ij (by omega)
    rw [old Q j hj] at h
    omega
  rintro (lo|⟨top,i,hi,start,cap⟩)
  · refine ⟨_,le_rfl,?_,fun j lt le => (lt.not_ge le).elim⟩
    rwa [List.take_length,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
  refine ⟨i,by omega,by rw [old L i hi];omega,fun j ij hj => ?_⟩
  rcases hj.eq_or_lt with eq|lt
  · rwa [eq,List.take_length,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
  have before : j ≤ w.length := by omega
  rw [old Q j before]
  exact Nat.sub_le_iff_le_add.mp (cap j ij before)

theorem chase_clip {L Q : Point α β} (B : ℕ) (lo : Clips L) (hi : Clips Q) :
    Clips (chase B L Q) := by
  intro w r s pre
  induction w using List.reverseRecOn with
  | nil => rw [chase_nil,chase_nil,lo _ pre]
  | append_singleton w a ih =>
    rw [chase_step,chase_step,lo _ pre,hi _ pre,ih]
    omega

namespace Source

variable [DecidableEq β] (m : Source α β) {i k : ℕ} {L U H : Point α β}

def pivot (i : ℕ) (L U : Point α β) : Point α β :=
  chase m.speed L fun w r => min (U w r) (m.rank i w r)

theorem pivot_clip (i : ℕ) (lo : Clips L) (hi : Clips U) : Clips (m.pivot i L U) := by
  apply chase_clip _ lo
  intro w r s pre
  dsimp only
  rw [hi _ pre,m.rank_clip i _ pre]
  omega

theorem pivot_bounds (i : ℕ) (L U : Point α β) (w : Word α) (r : Word β) :
    L w r ≤ m.pivot i L U w r ∧
      m.pivot i L U w r ≤ max (L w r) (min (U w r) (m.rank i w r)) := by
  unfold pivot
  cases w using List.reverseRecOn with
  | nil => rw [chase_nil];omega
  | append_singleton => rw [chase_step];omega

theorem pivot_step (i : ℕ) (L U : Point α β) (w : Word α) (a : α) (r : Word β) :
    m.pivot i L U (w ++ [a]) r ≤
      max (L (w ++ [a]) r) (m.pivot i L U w r + m.speed) := by
  unfold pivot
  rw [chase_step]
  omega

def gate (H U : Point α β) : Point α β := fun w r =>
  ((Finset.range (U w r)).filter fun j => m.request w r j ≤ H w r).sup Nat.succ

theorem lt_gate {w : Word α} {r : Word β} {j : ℕ} :
    j < m.gate H U w r ↔ j < U w r ∧ m.request w r j ≤ H w r := by
  change j+1 ≤ _ ↔ _
  unfold gate
  rw [Finset.le_sup_iff (Nat.succ_pos j)]
  constructor
  · rintro ⟨k,hk,le⟩
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp hk
    have jk := Nat.le_of_succ_le_succ le
    obtain ⟨z,lt,a,b⟩ := m.request_spec w r j
    exact ⟨jk.trans_lt (Finset.mem_range.mp mem),
      (le_min a b).trans ((m.le_request w (lt.trans jk)).trans h)⟩
  exact fun ⟨lt,h⟩ => ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,h⟩,le_rfl⟩

theorem gate_bounds {w : Word α} {r : Word β} (h : H w r ≤ U w r) :
    H w r ≤ m.gate H U w r ∧ m.gate H U w r ≤ U w r := by
  constructor
  · by_contra! lt
    exact (lt_irrefl _) (m.lt_gate.mpr ⟨lt.trans_le h,(m.request_le ..).trans lt.le⟩)
  exact le_of_not_gt fun lt => lt_irrefl _ (m.lt_gate.mp lt).1

theorem gate_clip (lo : Clips H) (hi : Clips U) : Clips (m.gate H U) := by
  intro w r s pre
  apply eq_of_forall_le_iff
  rintro (_|j)
  · simp
  change j < _ ↔ j < _
  rw [lt_min_iff,m.lt_gate,m.lt_gate,hi _ pre,lo _ pre]
  by_cases lt : j < r.length
  · rw [m.request_clip w pre lt]
    have := m.request_le w s j
    omega
  omega

/-- Only requests strictly between the endpoints need a rank. -/
def Window (i k : ℕ) (L U : Point α β) :=
  ∀ w r j, j < U w r → L w r < m.request w r j →
    ∃ b, i ≤ b ∧ b < i+k ∧ m.request w r j ≤ m.rank b w r ∧ m.rank b w r ≤ j

theorem initial : m.Window 0 m.capacity (fun _ _ => 0) m.outer := by
  intro w r j _ pos
  obtain ⟨b,lt,h⟩ := m.rank_hits w r j pos
  exact ⟨b,Nat.zero_le _,by omega,h⟩

variable {m}

theorem Window.left (h : m.Window i (k+1) L U) :
    m.Window (i+1) k L (m.pivot i L U) := by
  intro w r j lt pos
  have := m.request_le w r j
  have := m.pivot_bounds i L U w r
  obtain ⟨b,lo,hi,hit,le⟩ := h w r j (by omega) pos
  have ne : b ≠ i := by rintro rfl;omega
  exact ⟨b,by omega,by omega,hit,le⟩

theorem Window.right (h : m.Window i (k+1) L U) :
    m.Window i k (m.gate (m.pivot i L U) U) U := by
  intro w r j lt pos
  let H := m.pivot i L U
  let p := m.gate H U w r
  have pj : p < j := pos.trans_le (m.request_le ..)
  have above : H w r < m.request w r p :=
    lt_of_not_ge fun le => lt_irrefl p (m.lt_gate.mpr ⟨pj.trans lt,le⟩)
  have low : L w r < m.request w r p := (m.pivot_bounds i L U w r).1.trans_lt above
  obtain ⟨b,_,hi,_,le⟩ := h w r p (pj.trans lt) low
  obtain ⟨c,lo,_,hit,last⟩ := h w r j lt ((low.trans_le (m.request_le ..)).trans pos)
  have cb : c < b := lt_of_not_ge fun ge =>
    pos.not_ge (hit.trans ((m.rank_anti ge w r).trans le))
  exact ⟨c,lo,by omega,hit,last⟩

/-- A disappearing gate vertex must also disappear from the upper tree. -/
theorem Window.gate_step (h : m.Window i k L U) (w : Word α) (a : α) (r : Word β) :
    min (U (w ++ [a]) r) (m.gate (m.pivot i L U) U w r) ≤
      m.gate (m.pivot i L U) U (w ++ [a]) r := by
  by_contra! lt
  let j := m.gate (m.pivot i L U) U (w ++ [a]) r
  obtain ⟨top,old⟩ := lt_min_iff.mp lt
  have past := (m.lt_gate.mp old).2
  have above : m.pivot i L U (w ++ [a]) r < m.request (w ++ [a]) r j :=
    lt_of_not_ge fun le => lt_irrefl j (m.lt_gate.mpr ⟨top,le⟩)
  obtain ⟨b,lo,_,hit,_⟩ := h _ _ _ top ((m.pivot_bounds i L U _ _).1.trans_lt above)
  have rank := hit.trans (m.rank_anti lo (w ++ [a]) r)
  apply above.not_ge
  unfold pivot
  rw [chase_step]
  exact le_max_of_le_right (le_min (le_min ((m.request_le ..).trans top.le) rank)
    ((m.request_step w a r j).trans (Nat.add_le_add_right past _)))

end Source
end CellularAutomata.Advice.Smoothing
