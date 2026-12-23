import CellularAutomata.proofs.uniform_local.packing.snapshots

/-!
# Equally spaced events

Describe a finite stream by its first height, stride, count and payload.
The stride is a logical height difference, not a physical delay.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

variable {E α : Type}

def Train (u : ℕ → Option E) (b s l : ℕ) (f : ℕ → E) :=
  ∀ t x, u t = some x ↔ ∃ i < l, t = b+s*i ∧ f i = x

namespace Train

def seen (u : ℕ → Option E) (t : ℕ) := (List.range t).filterMap u

theorem next (u : ℕ → Option E) (t : ℕ) :
    seen u (t+1) = seen u t ++ (u t).toList := by
  rw [seen,seen,List.range_succ,List.filterMap_append]
  cases e : u t <;> simp [e]

theorem interval (u : ℕ → Option E) {a t : ℕ} (le : a ≤ t) :
    seen u a ++ (List.range' a (t-a)).filterMap u = seen u t := by
  rw [seen,seen,← List.filterMap_append,List.range'_eq_map_range,← List.range_add,
    Nat.add_sub_of_le le]

variable {u : ℕ → Option E} {b s l : ℕ} {f : ℕ → E} (h : Train u b s l f)

include h

private theorem gap {a t : ℕ} (miss : ∀ i < l, a ≤ b+s*i → t ≤ b+s*i) :
    (List.range' a (t-a)).filterMap u = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro j hj
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hj
  cases eq : u j with
  | none => rfl
  | some x =>
    obtain ⟨i,lt,rfl,_⟩ := (h _ _).mp eq
    have := miss i lt lo
    omega

theorem before (pos : 0 < s) {r t : ℕ} (le : r ≤ l) (past : ∀ i < r, b+s*i < t)
    (rest : r = l ∨ t ≤ b+s*r) : seen u t = (List.range r).map f := by
  induction r generalizing t with
  | zero =>
    have off : t ≤ b ∨ l = 0 := by rw [Nat.mul_zero] at rest; omega
    simpa [seen,List.range_eq_range'] using
      h.gap (a := 0) (t := t) (fun i lt _ => by omega)
  | succ r ih =>
    have eq := ih (t := b+s*r) (by omega) (fun i lt =>
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt pos) _) (.inr le_rfl)
    have pulse := (h (b+s*r) (f r)).mpr ⟨r,le,rfl,rfl⟩
    have empty := h.gap (a := b+s*r+1) (t := t) (by
      intro i il after
      have ri := Nat.lt_of_mul_lt_mul_left (show s*r < s*i by omega)
      have := Nat.mul_le_mul_left s (show r+1 ≤ i from ri)
      omega)
    rw [← interval u (show b+s*r+1 ≤ t from past r (by omega)),
      empty,List.append_nil,next,eq,pulse,List.range_succ,List.map_append]
    rfl

theorem nth (pos : 0 < s) {i : ℕ} (hi : i < l) :
    seen u (b+s*i) = (List.range i).map f :=
  h.before pos hi.le (fun _ lt =>
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt pos) _) (.inr le_rfl)

theorem separated {a t : ℕ} (width : t ≤ a+s) :
    ((List.range' (a+1) (t-a)).filterMap u).length ≤ 1 := by
  by_cases any : ∃ i < l, a < b+s*i ∧ b+s*i ≤ t
  · obtain ⟨i,il,lo,hi⟩ := any
    have front := h.gap (a := a+1) (t := b+s*i) (by
      intro j _ ja
      by_contra! bad
      have lt := Nat.lt_of_mul_lt_mul_left (show s*j < s*i by omega)
      have le := Nat.mul_le_mul_left s (show j+1 ≤ i from lt)
      rw [Nat.mul_succ] at le
      omega)
    have back := h.gap (a := b+s*i+1) (t := t+1) (by
      intro j _ ja
      have lt := Nat.lt_of_mul_lt_mul_left (show s*i < s*j by omega)
      have le := Nat.mul_le_mul_left s (show i+1 ≤ j from lt)
      rw [Nat.mul_succ] at le
      omega)
    have split : List.range' (a+1) (t-a) =
        List.range' (a+1) (b+s*i-(a+1)) ++ ((b+s*i) :: List.range' (b+s*i+1) (t+1-(b+s*i+1))) := by
      rw [← List.range'_succ,show t-a = (b+s*i-(a+1))+(t+1-(b+s*i+1)+1) by omega,
        ← List.range'_append_1,show a+1+(b+s*i-(a+1)) = b+s*i by omega]
    rw [split,List.filterMap_append,front,List.filterMap_cons_some
      ((h _ _).mpr ⟨i,il,rfl,rfl⟩),back]
    exact le_rfl
  have empty := h.gap (a := a+1) (t := t+1) (fun i lt after =>
    Nat.lt_of_not_ge fun le => any ⟨i,lt,after,le⟩)
  rw [Nat.succ_sub_succ_eq_sub] at empty
  rw [empty]
  exact Nat.zero_le _

omit h in
theorem suitable {C : CellAutomaton (Option α) (Option E)} {y : Word α} {span : ℕ}
    (train : Train (event C y) b s l f) (pos : 0 < s) (wide : span ≤ s)
    (lo : bottom y.length < b) (hi : ∀ i < l, b+s*i ≤ top y.length) :
    Suitable C y span l ∧ packet C y = (List.range l).map f := by
  have low := train.before pos (t := bottom y.length+1) (Nat.zero_le l) (by simp)
    (Or.inr (by omega))
  have high := train.before pos (t := y.length) le_rfl
    (fun i lt => by have := hi i lt; unfold top at this; omega) (.inl rfl)
  have eq : packet C y = (List.range l).map f := by
    by_cases ne : y.length = 0
    · have small : l = 0 := by
        by_contra! nz
        have := hi 0 (by omega)
        unfold top at this; omega
      simp [packet,ne,between,small]
    have split := interval (event C y) (show bottom y.length+1 ≤ y.length by unfold bottom; omega)
    rw [low,high,List.range_zero,List.map_nil,List.nil_append] at split
    rw [packet,between,show y.length-1-bottom y.length = y.length-(bottom y.length+1) by omega]
    exact split
  refine ⟨⟨fun a t _ _ range _ => train.separated (by omega),?_,by simp [eq]⟩,eq⟩
  rw [between,show y.length-1-top y.length = y.length-(top y.length+1) by omega]
  exact train.gap fun i lt after => by have := hi i lt; omega

end Train
end CellularAutomata.UniformLocal.Pace.Packing
