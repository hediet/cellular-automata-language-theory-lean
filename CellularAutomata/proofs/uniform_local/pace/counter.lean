import CellularAutomata.proofs.uniform_local.fan

/-!
# A linearly indexed family of input colours

Write an index below `k` in binary, low bit last, followed by a fixed
number of independent bits. Before the independent bits the total
number of distinct prefixes, summed over all lengths, is at most `3*k`.
-/

namespace CellularAutomata.UniformLocal.Pace.Counter

variable {α : Type}

def digits (n i : ℕ) : Word Bool :=
  (List.range n).map fun j => i.testBit (n-1-j)

@[simp] theorem length_digits (n i : ℕ) : (digits n i).length = n := by simp [digits]

theorem get (n i j : ℕ) (lt : j < n) :
    (digits n i)[j]'(by simpa using lt) = i.testBit (n-1-j) := by simp [digits]

theorem take (n i r : ℕ) (le : r ≤ n) :
    (digits n i).take r = digits r (i/2^(n-r)) := by
  apply List.ext_getElem (by simp [le])
  intro j _ hj
  rw [length_digits] at hj
  rw [List.getElem_take,get _ _ _ (hj.trans_le le),get _ _ _ hj,Nat.testBit_div_two_pow]
  congr 1
  omega

theorem unique {n i j : ℕ} (hi : i < 2^n) (hj : j < 2^n)
    (same : digits n i = digits n j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases lt : t < n
  · have eq := congrArg (fun w => w[n-1-t]?) same
    have inside : n-1-t < n := by omega
    simp only [List.getElem?_eq_getElem (by simp;omega : n-1-t < (digits n i).length),
      List.getElem?_eq_getElem (by simp;omega : n-1-t < (digits n j).length),get _ _ _ inside,
      show n-1-(n-1-t) = t by omega,Option.some.injEq] at eq
    exact eq
  have le := Nat.pow_le_pow_right (n := 2) (by decide) (not_lt.mp lt)
  rw [Nat.testBit_lt_two_pow (hi.trans_le le),Nat.testBit_lt_two_pow (hj.trans_le le)]

def ink (a g i h : ℕ) := digits a i ++ digits g h

def mark (v : Word α) (a g i h : ℕ) := v ⨂ ink a g i h

theorem mark_len (v : Word α) {a g : ℕ} (len : a+g = v.length) (i h : ℕ) :
    (mark v a g i h).length = v.length := by simp [mark,ink,len]

theorem recover (v : Word α) {a g : ℕ} (len : a+g = v.length) (i h : ℕ) :
    (mark v a g i h).map Prod.snd = ink a g i h :=
  List.map_snd_zip (by simp [ink,len])

theorem distinct {k a g : ℕ} (bound : k ≤ 2^a) :
    Function.Injective (fun z : Fin k × Fin (2^g) => ink a g z.1 z.2) := by
  rintro ⟨i,h⟩ ⟨j,l⟩ eq
  change digits a i ++ digits g h = digits a j ++ digits g l at eq
  have first : digits a i = digits a j := by
    simpa [List.take_append] using congrArg (List.take a) eq
  rw [first] at eq
  exact Prod.ext (Fin.ext (unique (i.isLt.trans_le bound) (j.isLt.trans_le bound) first))
    (Fin.ext (unique h.isLt l.isLt (List.append_cancel_left eq)))

variable [Alphabet α]

def part (v : Word α) (a : ℕ) :=
  (Finset.range a).biUnion fun d =>
    (Finset.range (v.length/2^d+1)).image fun j => v ⨂ digits (a-d) j

theorem covers {v : Word α} {a g i r : ℕ} (hi : i < v.length) (lt : r < a) (h : ℕ) :
    (mark v a g i h).take (r+1) ∈ part v a := by
  let d := a-(r+1)
  have small : i/2^d < v.length/2^d+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)
  refine Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr (by unfold d;omega),
    Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr small,?_⟩⟩
  rw [show a-d = r+1 by unfold d;omega,← take a i _ lt]
  have eq : (ink a g i h).take (r+1) = (digits a i).take (r+1) :=
    List.take_append_of_le_length (by simpa)
  rw [← eq,mark]
  apply List.ext_getElem (by simp;omega)
  intro j _ _
  simp

theorem short {v : Word α} {a : ℕ} : ∀ w ∈ part v a, w.length ≤ v.length := by
  intro w hw
  obtain ⟨_,_,mem⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp mem
  simp

private theorem halves (n a : ℕ) :
    (∑ d ∈ Finset.range a, (n/2^d+1)) ≤ 2*n+a := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ',← Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
    have := ih (n/2)
    omega

theorem size (v : Word α) (a : ℕ) (le : a ≤ v.length) : (part v a).card ≤ 3*v.length := by
  apply Finset.card_biUnion_le.trans
  refine (Finset.sum_le_sum (fun d _ => Finset.card_image_le.trans_eq (Finset.card_range _))).trans
    ((halves v.length a).trans (by omega))

end CellularAutomata.UniformLocal.Pace.Counter
