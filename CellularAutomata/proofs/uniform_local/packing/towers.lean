import CellularAutomata.proofs.uniform_local.packing.early

/-!
# A fixed-height upper bound for the actual packing threshold

The height may depend on the table, but not on the requested gain.
Keep it symbolic: expanding even the number of depth bands would be
prohibitive. All logarithms are truncated binary logarithms.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

def tower : ℕ → ℕ → ℕ
  | 0,x => x
  | a+1,x => 2^tower a x

def logs (a d : ℕ) := (Nat.log 2)^[a] d

theorem tower_mono (a : ℕ) : Monotone (tower a) := by
  intro x y le
  induction a with
  | zero => exact le
  | succ a ih => exact Nat.pow_le_pow_right (by decide) ih

theorem tower_height (x : ℕ) : Monotone (fun a => tower a x) := by
  apply monotone_nat_of_le_succ
  exact fun _ => Nat.lt_two_pow_self.le

theorem logs_mono (a : ℕ) : Monotone (logs a) := Nat.log_monotone.iterate a

theorem logs_tower (a x : ℕ) : logs a (tower a x) = x := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [logs,Function.iterate_succ_apply,tower,Nat.log_pow (by decide : 1 < 2)]
    exact ih

theorem tower_logs {a d : ℕ} (large : tower a 1 ≤ d) : tower a (logs a d) ≤ d := by
  induction a generalizing d with
  | zero => exact le_rfl
  | succ a ih =>
    rw [tower] at large
    have low := Nat.le_log_of_pow_le (by decide : 1 < 2) large
    rw [tower,logs,Function.iterate_succ_apply]
    exact (Nat.pow_le_pow_right (by decide) (ih low)).trans
      (Nat.pow_log_le_self _ (Nat.ne_of_gt ((by positivity : 0 < 2^tower a 1).trans_le large)))

def Elementary (f : ℕ → ℕ) := ∃ a, ∀ x, f x ≤ tower a x

namespace Elementary

theorem input : Elementary (fun x => x) := ⟨0,fun _ => le_rfl⟩

theorem const (c : ℕ) : Elementary (fun _ => c) := by
  refine ⟨c,fun x => ?_⟩
  induction c with
  | zero => exact Nat.zero_le _
  | succ c ih => exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)

variable {f g : ℕ → ℕ}

private theorem join (hf : Elementary f) (hg : Elementary g) :
    ∃ a, ∀ x, f x ≤ tower a x ∧ g x ≤ tower a x := by
  obtain ⟨a,lf⟩ := hf
  obtain ⟨b,lg⟩ := hg
  exact ⟨max a b,fun x => ⟨(lf x).trans (tower_height x (le_max_left ..)),
    (lg x).trans (tower_height x (le_max_right ..))⟩⟩

private theorem twice (x : ℕ) : x+x ≤ 2^2^x := by
  have big := Nat.lt_two_pow_self (n := x)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show x+1 ≤ 2^x from big))
  rw [pow_succ]; omega

private theorem square (x : ℕ) : x*x ≤ 2^2^2^x := by
  have le := Nat.lt_two_pow_self (n := x)
  apply (Nat.mul_le_mul le.le le.le).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (twice x)

theorem add (hf : Elementary f) (hg : Elementary g) : Elementary (fun x => f x+g x) := by
  obtain ⟨a,h⟩ := join hf hg
  exact ⟨a+2,fun x => (Nat.add_le_add (h x).1 (h x).2).trans (twice _)⟩

theorem mul (hf : Elementary f) (hg : Elementary g) : Elementary (fun x => f x*g x) := by
  obtain ⟨a,h⟩ := join hf hg
  exact ⟨a+3,fun x => (Nat.mul_le_mul (h x).1 (h x).2).trans (square _)⟩

theorem pow (hf : Elementary f) (hg : Elementary g) : Elementary (fun x => f x^g x) := by
  obtain ⟨a,h⟩ := join hf hg
  refine ⟨a+4,fun x => ?_⟩
  apply (Nat.pow_le_pow_left ((h x).1.trans Nat.lt_two_pow_self.le) (g x)).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ (h x).2).trans (square _))

theorem log (hf : Elementary f) : Elementary (fun x => Nat.log 2 (f x)) := by
  obtain ⟨a,h⟩ := hf
  exact ⟨a,fun x => (Nat.log_le_self ..).trans (h x)⟩

open MovingCuts

private theorem depth (R J D Q : ℕ) (w : Elementary f) :
    Elementary (fun x => depthBound R J D Q (f x)) := by
  unfold depthBound
  generalize bands R J = n
  induction n with
  | zero => exact const 0
  | succ n ih =>
    have a := ((const (10*R)).mul w).log.add (const 1)
    have b := (const 1).add ((const (40*R*J*(5*R))).mul ((const Q).pow ih))
    have c := ((const 4).pow a).mul b
    simp only [Function.iterate_succ_apply']
    exact (ih.add ((const (D+1)).mul (w.mul c))).add (const 1)

theorem packing {α β : Type} [Alphabet β] (T : Table (Option α) (Option β)) (D : ℕ)
    (w : Elementary f) : Elementary (fun x => threshold T D (f x)) :=
  (const _).mul ((depth _ _ _ _ w).add (const 1))

end Elementary
end CellularAutomata.UniformLocal.Pace.Packing
