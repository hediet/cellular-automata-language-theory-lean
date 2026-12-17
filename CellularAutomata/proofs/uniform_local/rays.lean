import CellularAutomata.proofs.uniform_local.paths

/-!
# Paths at a fixed offset from the centre

Follow the centre child of a target cone at offset `j` until the path
hits the right edge of the initial word. At the top, `j` steps along
the right child lead from the root to this line. The payload and height
of any sufficiently high node on the line recover its column and offset.
-/

namespace CellularAutomata.UniformLocal.Ray

variable {β ι : Type} {y : Word β} {j u k t : ℕ}

def point (y : Word β) (j t : ℕ) :=
  tip t (y.take (t+j+1))

def base (y : Word β) (j u : ℕ) := point y j (u-1-j)

def From (y : Word β) (j u : ℕ) (z : Term (Option β)) : Prop :=
  ∃ t, u-1-j ≤ t ∧ t < y.length ∧ z = point y j t

theorem decode (enough : j ≤ t) (inside : t+j+1 ≤ y.length) :
    (point y j t).payload = y.take (t+j+1) ∧
    (point y j t).payload.length - 1 - (point y j t).height = j := by
  unfold point
  rw [tip_payload _ _ (by rw [List.length_take];omega),tip_height,List.length_take]
  exact ⟨rfl,by omega⟩

theorem decode_base (wide : 2*j+1 ≤ u) (inside : u ≤ y.length) :
    (base y j u).payload = y.take u ∧
    (base y j u).payload.length = u ∧
    (base y j u).payload.length - 1 - (base y j u).height = j := by
  obtain ⟨eq,offset⟩ := decode (by omega : j ≤ u-1-j) (y := y) (by omega)
  rw [show u-1-j+j+1 = u by omega] at eq
  exact ⟨eq,by rw [base,eq,List.length_take,min_eq_left inside],offset⟩

private theorem below (y : Word β) (j t : ℕ) :
    y.take (t+j+1) = (y.take (t+1+j+1)).dropLast ∨
    y.take (t+j+1) = y.take (t+1+j+1) := by
  by_cases h : y.length ≤ t+j+1
  · right
    rw [List.take_of_length_le h,List.take_of_length_le (by omega)]
  · left
    rw [List.dropLast_eq_take,List.length_take,List.take_take]
    congr 1
    omega

def family (y : ι → Word β) (j u : ι → ℕ)
    (inj : Function.Injective fun i => base (y i) (j i) (u i))
    (pos : ∀ i, 0 < (y i).length) (inside : ∀ i, u i ≤ (y i).length) :
    Probe.Paths (Option β) ι where
  top i := root (y i)
  base i := base (y i) (j i) (u i)
  inj := inj
  onPath i := From (y i) (j i) (u i)
  starts i := by
    have := pos i
    have := inside i
    refine ⟨(y i).length-1,by omega,by omega,?_⟩
    rw [point,List.take_of_length_le (by omega)]
    rfl
  leaf i a := by
    rintro ⟨_|t,lower,_,eq⟩
    · rw [base,show u i-1-j i = 0 by omega]
      exact eq
    · contradiction
  node i l c r := by
    rintro ⟨_|t,lower,upper,eq⟩
    · contradiction
    by_cases bottom : u i-1-j i = t+1
    · left
      rw [base,bottom]
      exact eq
    rw [point,tip, Term.node.injEq] at eq
    right;right
    rcases below (y i) (j i) t with shorter|same
    · left
      refine ⟨t,by omega,by omega,?_⟩
      rw [point,shorter,eq.2.1]
    · right
      refine ⟨t,by omega,by omega,?_⟩
      rw [point,same,eq.2.2]

/-- When extending a path down from `k`, the new forbidden states recover
prefixes of lengths in `[u,k)` as well as their path index. -/
theorem segment {z : Term (Option β)} (wide : 2*j+1 ≤ u) (inside : k ≤ y.length)
    (new : From y j u z) (old : ¬From y j k z) :
    u ≤ z.payload.length ∧ z.payload.length < k ∧ z.payload = y.take z.payload.length ∧
    z.payload.length - 1 - z.height = j := by
  obtain ⟨t,lo,hi,rfl⟩ := new
  have top : ¬ k-1-j ≤ t := fun h => old ⟨t,h,hi,rfl⟩
  obtain ⟨eq,offset⟩ := decode (by omega : j ≤ t) (y := y) (by omega)
  have len : (point y j t).payload.length = t+j+1 := by
    rw [eq,List.length_take,min_eq_left (by omega)]
  exact ⟨by omega,by omega,by rw [len,eq],offset⟩

end CellularAutomata.UniformLocal.Ray
