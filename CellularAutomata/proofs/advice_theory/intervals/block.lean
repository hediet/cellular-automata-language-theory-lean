import CellularAutomata.proofs.advice_theory.local_horizon.closure
import CellularAutomata.proofs.advice_theory.marked_prefix.lt.async_transform

namespace CellularAutomata.Intervals

open MarkedPrefix LT LocalHorizon

/-- Inactive, or an input symbol with first and last flags. -/
abbrev Letter (α : Type) := Option (α × Bool × Bool)

variable {α : Type} {q : ℕ}

def Segment (w : Word (Letter α)) (l : ℕ) (u : Word α) : Prop :=
  ∀ i, ∀ (_lo : l ≤ i) (_hi : i < l+u.length),
    w[i]? = some (some (u[i-l]'(by omega),decide (i=l),decide (i+1=l+u.length)))

abbrev Block (α : Type) (q : ℕ) := Fin q → Letter α

def block (q : ℕ) (w : Word (Letter α)) (p : ℕ) : Block α q :=
  fun j => w[p*q+j.val]?.join

def start (x : Letter α) := x.any (fun a => a.2.1)
def stop (x : Letter α) := x.any (fun a => a.2.2)

def left (B : Block α q) (i : Fin q) := decide (∃ j ≤ i, start (B j))
def right (B : Block α q) (i : Fin q) := decide (∃ j ≥ i, stop (B j))

/-- Each occupied slot gets the packet masked to its own interval. -/
def slice (B : Block α q) (i j : Fin q) : Option α :=
  if (∃ k ≤ i, j < k ∧ start (B k)) ∨ (∃ k ≥ i, k < j ∧ stop (B k))
    then none else (B j).map Prod.fst

variable {w : Word (Letter α)} {u : Word α} {l p : ℕ}

theorem Segment.entry (s : Segment w l u) (j : Fin q) (lo : l ≤ p*q+j.val)
    (hi : p*q+j.val < l+u.length) :
    block q w p j = some (u[p*q+j.val-l]'(by omega),decide (p*q+j.val=l),
      decide (p*q+j.val+1=l+u.length)) := by
  unfold block
  rw [s _ lo hi]; rfl

theorem Segment.cuts (s : Segment w l u) (i : Fin q)
    (lo : l ≤ p*q+i.val) (hi : p*q+i.val < l+u.length) (j : Fin q) :
    ((∃ k ≤ i, j < k ∧ start (block q w p k)) ↔ p*q+j.val < l) ∧
    ((∃ k ≥ i, k < j ∧ stop (block q w p k)) ↔ l+u.length ≤ p*q+j.val) := by
  constructor
  · constructor
    · rintro ⟨k,hk,hj,h⟩
      by_contra! h'
      rw [s.entry k (by omega) (by omega)] at h
      simp [start] at h; omega
    · intro h
      let k : Fin q := ⟨l-p*q,by omega⟩
      have eq : p*q+k.val = l := by dsimp [k]; omega
      exact ⟨k,by omega,by omega,by rw [s.entry k (by omega) (by omega)];simp [start,eq]⟩
  · constructor
    · rintro ⟨k,hk,hj,h⟩
      by_contra! h'
      rw [s.entry k (by omega) (by omega)] at h
      simp [stop] at h; omega
    · intro h
      let k : Fin q := ⟨l+u.length-1-p*q,by omega⟩
      have eq : p*q+k.val+1 = l+u.length := by dsimp [k]; omega
      exact ⟨k,by omega,by omega,by rw [s.entry k (by omega) (by omega)];simp [stop,eq]⟩

theorem Segment.edges (s : Segment w l u) (i : Fin q)
    (lo : l ≤ p*q+i.val) (hi : p*q+i.val < l+u.length) :
    left (block q w p) i = decide (p*q ≤ l) ∧
    right (block q w p) i = decide (l+u.length ≤ p*q+q) := by
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp only [left,right,decide_eq_true_eq]
  · constructor
    · rintro ⟨k,hk,h⟩
      by_contra! h'
      rw [s.entry k (by omega) (by omega)] at h
      simp [start] at h; omega
    · intro h
      let k : Fin q := ⟨l-p*q,by omega⟩
      have eq : p*q+k.val = l := by dsimp [k]; omega
      exact ⟨k,by omega,by rw [s.entry k (by omega) (by omega)];simp [start,eq]⟩
  · constructor
    · rintro ⟨k,hk,h⟩
      by_contra! h'
      rw [s.entry k (by omega) (by omega)] at h
      simp [stop] at h; omega
    · intro h
      let k : Fin q := ⟨l+u.length-1-p*q,by omega⟩
      have eq : p*q+k.val+1 = l+u.length := by dsimp [k]; omega
      exact ⟨k,by omega,by rw [s.entry k (by omega) (by omega)];simp [stop,eq]⟩

def shifted (u : Word α) (l a q : ℕ) : Config (Option α) :=
  fun z => word_to_config u (z + ((a:ℤ)*q-l))

theorem Segment.slice_eq (s : Segment w l u) (i : Fin q) (a r : ℕ)
    (lo : l ≤ (a+r)*q+i.val) (hi : (a+r)*q+i.val < l+u.length) :
    slice (block q w (a+r)) i = SpeedupKx.compress q (shifted u l a q) r := by
  funext j
  change _ = word_to_config u ((r:ℤ)*q+j+((a:ℤ)*q-l))
  rw [show (r:ℤ)*q+j+((a:ℤ)*q-l) = ↑((a+r)*q+j.val : ℕ) - (l:ℤ) by push_cast; ring]
  unfold slice
  simp only [(s.cuts i lo hi j).1,(s.cuts i lo hi j).2]
  split
  next h =>
    unfold word_to_config
    split <;> first | rfl | omega
  next h =>
    rw [s.entry j (by omega) (by omega),← Int.natCast_sub (by omega : l ≤ (a+r)*q+j.val),
      word_to_config_natcast_eq (by omega : (a+r)*q+j.val-l < u.length)]
    rfl

end CellularAutomata.Intervals
