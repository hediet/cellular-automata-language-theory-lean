import CellularAutomata.proofs.uniform_local.batches
import CellularAutomata.proofs.advice_theory.middle_exp_two_stage
import CellularAutomata.proofs.advice_theory.rev_is_rt_advice

/-!
# One prefix chain is not enough

Arbitrary behavior at powers of two adds only a geometric sum to the
prefix count on any one branch. But many words with a shared stem and
different short tails can force many disjoint long branches in the output.
-/

namespace CellularAutomata.UniformLocal

variable {α β : Type} [DecidableEq α] [DecidableEq β] {A : Advice α β}

private theorem trie_append_le (stem : Word α) (tails : Finset (Word α)) (d : ℕ)
    (lengths : ∀ s ∈ tails, s.length = d) :
    (trie (tails.image (stem ++ ·))).card ≤ stem.length+1 + tails.card*(d+1) := by
  have cover : trie (tails.image (stem ++ ·)) ⊆
      chain stem ∪ (trie tails).image (stem ++ ·) := by
    intro u hu
    obtain ⟨v, hv, sub⟩ := mem_trie.mp hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    rw [← List.mem_inits, List.inits_append, List.mem_append] at sub
    rw [Finset.mem_union]
    rcases sub with left | right
    · show _ ∨ _
      exact Or.inl (List.mem_toFinset.mpr left)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp right
      exact Or.inr (Finset.mem_image.mpr ⟨w, mem_trie.mpr
        ⟨s, hs, (List.mem_inits _ _).mp (List.mem_of_mem_tail hw)⟩, rfl⟩)
  apply (Finset.card_le_card cover).trans
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add (card_chain_le _) (Finset.card_image_le.trans ?_)
  exact Finset.card_biUnion_le_card_mul tails chain _ fun s hs =>
    (card_chain_le s).trans (by rw [lengths s hs])

/-- A long shared stem cannot split into arbitrarily many distinct early
outputs in response to short continuations. Count the stem only once. -/
theorem BoundedDistortion.fan (h : BoundedDistortion A) :
    ∃ K : ℕ, ∀ (stem : Word α) (tails : Finset (Word α)) (d : ℕ),
      (∀ s ∈ tails, s.length = d) →
      (tails.image fun s => (A (stem ++ s)).take d).card * (stem.length+1) ≤
        (stem.length+1 + tails.card*(d+1)) * K := by
  obtain ⟨K, bound⟩ := h.linear
  refine ⟨K, ?_⟩
  intro stem tails d lengths
  let batch := tails.image (stem ++ ·)
  have len (w : Word α) (hw : w ∈ batch) : w.length = stem.length+d := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
    rw [List.length_append, lengths s hs]
  have spread := spread_le_trie (batch.image A) d stem.length fun v hv => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rw [advice_len, len w hw, Nat.add_comm]
  rw [Finset.image_image, Finset.image_image] at spread
  exact spread.trans <| (bound batch).trans
    (Nat.mul_le_mul_right K (trie_append_le stem tails d lengths))

/-- Reversal on an unbounded set of *whole lengths* already violates the
batch test, regardless of the behavior at the remaining lengths. -/
theorem not_distortion_of_reversals {A : Advice Bool Bool}
    (often : ∀ N : ℕ, ∃ n ≥ N, ∀ w : Word Bool, w.length = n → A w = w.reverse) :
    ¬BoundedDistortion A := by
  intro h
  obtain ⟨K, fan⟩ := h.fan
  -- Fix the tails first, then choose a reversal length with a dominant stem.
  let d := 2*K
  let tails := (Finset.univ : Finset (Fin d → Bool)).image List.ofFn
  have len : ∀ s ∈ tails, s.length = d := by
    intro s hs
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hs
    exact List.length_ofFn
  have many : 2*K < tails.card := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.lt_two_pow_self
  obtain ⟨n, large, rev⟩ := often (tails.card*(d+1)+d+2)
  let stem := List.replicate (n-d) false
  have size : stem.length = n-d := List.length_replicate
  have bound := fan stem tails d len
  have distinct : Set.InjOn (fun s => (A (stem ++ s)).take d) (tails : Set (Word Bool)) := by
    have read (s : Word Bool) (hs : s ∈ tails) : (A (stem ++ s)).take d = s.reverse := by
      rw [rev _ (by rw [List.length_append, len s hs]; omega), List.reverse_append,
        List.take_append_of_le_length (by rw [List.length_reverse, len s hs]),
        List.take_of_length_le (by rw [List.length_reverse, len s hs])]
    intro s hs t ht eq
    exact List.reverse_injective ((read s hs).symm.trans (eq.trans (read t ht)))
  rw [Finset.card_image_of_injOn distinct] at bound
  apply (Nat.not_le_of_gt many)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos stem.length)
  calc
    tails.card*(stem.length+1) ≤ _ := bound
    _ ≤ (2*(stem.length+1))*K := Nat.mul_le_mul_right _ (by omega)
    _ = 2*K*(stem.length+1) := by ring

omit [DecidableEq α] in
private theorem dyadic_cost (A : Advice α β) (w : Word α) (k : ℕ) :
    ((Finset.range k).biUnion fun j => chain (A (w.take (2^j)))).card ≤ 2*2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert]
    apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add (card_chain_le _) ih).trans
    rw [advice_len, List.length_take, pow_succ]
    have := Nat.two_pow_pos k
    omega

/-- Even an arbitrary transformation on the exceptional lengths passes the
single-chain test if it is letterwise off the powers of two. -/
theorem quadratic_of_dyadic_exceptions (A : Advice α β) (usual : α → β)
    (off : ∀ w : Word α, isPowerOfTwo w.length ≠ true → A w = w.map usual) :
    QuadraticOnChains A := by
  apply LinearOnChains.quadratic
  refine ⟨5, ?_⟩
  intro w
  let e := Nat.log 2 w.length
  let exceptional := (Finset.range (e+1)).biUnion fun j => chain (A (w.take (2^j)))
  have cover : trie ((chain w).image A) ⊆ chain (w.map usual) ∪ exceptional := by
    intro v hv
    obtain ⟨y, hy, sub⟩ := mem_trie.mp hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have pre := mem_chain.mp hx
    rw [Finset.mem_union]
    by_cases power : isPowerOfTwo x.length = true
    · apply Or.inr
      show v ∈ exceptional
      obtain ⟨j, hj⟩ := (isPowerOfTwo_iff _).mp power
      have small : j ≤ e := Nat.le_log_of_pow_le Nat.one_lt_two (hj ▸ pre.length_le)
      have eq : w.take (2^j) = x := by rw [← hj, ← List.prefix_iff_eq_take.mp pre]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
        mem_chain.mpr (by rw [eq]; exact sub)⟩
    · apply Or.inl
      show v ∈ chain (w.map usual)
      rw [off _ power] at sub
      exact mem_chain.mpr (sub.trans (pre.map usual))
  have scale : 2^e ≤ w.length+1 := by
    by_cases empty : w.length = 0
    · simp [e, empty]
    · exact (Nat.pow_log_le_self 2 empty).trans (Nat.le_succ _)
  apply (Finset.card_le_card cover).trans
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add (card_chain_le _) (dyadic_cost A w (e+1))).trans
  rw [List.length_map, pow_succ]
  omega

/-- An effective separation: reverse just at powers of two; otherwise leave
the input unchanged. -/
def dyadicReversal : Advice Bool Bool where
  f w := if isPowerOfTwo w.length then Advice.rev Bool w else w
  len w := by split <;> simp

theorem dyadicReversal_quadratic : QuadraticOnChains dyadicReversal := by
  apply quadratic_of_dyadic_exceptions _ id
  intro w off
  simp [dyadicReversal, off]

/-- Retaining all input tracks and allowing arbitrary alphabet refinements
does not repair the single-chain test. -/
theorem dyadicReversal_lifted_quadratic {σ : Type} [Alphabet σ] (π : σ → Bool) :
    QuadraticOnChains (dyadicReversal.lift π).retainInput := by
  apply quadratic_of_dyadic_exceptions _ (fun a => (a, π a))
  intro w off
  change w.zip (dyadicReversal (w.map π)) = _
  have same : dyadicReversal (w.map π) = w.map π := by simp [dyadicReversal, off]
  rw [same]
  clear same off
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem dyadicReversal_unbounded : ¬BoundedDistortion dyadicReversal := by
  apply not_distortion_of_reversals
  intro N
  refine ⟨2^N, Nat.lt_two_pow_self.le, ?_⟩
  intro w len
  have power := (isPowerOfTwo_iff w.length).mpr ⟨N, len⟩
  simp [dyadicReversal, power, Advice.rev]

theorem dyadicReversal_not_uniform : ¬dyadicReversal.IsUniformlyLocallySimulatable :=
  fun h => dyadicReversal_unbounded h.distortion

end CellularAutomata.UniformLocal
