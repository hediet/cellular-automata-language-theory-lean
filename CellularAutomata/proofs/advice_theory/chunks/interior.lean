import CellularAutomata.proofs.advice_theory.chunks.singles
import CellularAutomata.proofs.advice_theory.chunks.tallies

/-!
# Removing the ends of all requests

Uniformity supplies a single ledger. For that ledger *every* metered
tail with linear sum of squares is already filled in linear time.
The remaining problem is just the interior, ending before those tails.
-/

namespace CellularAutomata.Advice.Unary

variable {β I : Type} [Alphabet β] [Alphabet I] {e : Edges I β} {A : Advice Unit β}
    {d h : ℕ → ℕ}

def part (A : Advice Unit β) (d : ℕ → ℕ) (t : ℕ) :=
  (Tiers.answers A (t+1)).drop (t+1-d (t+1))

theorem flat_iff_frames (meter : Meter series (fun t => d (t+1)))
    (le : ∀ t, d (t+1) ≤ t+1) : Flat A d ↔ Frames series (part A d) := by
  refine ⟨fun printed => ?_,flat_of_frames le⟩
  have back : Frames series fun t => (part A d t).reverse := by
    refine meter.units.fill ?_ (Printable.congr printed ?_)
    · intro t
      simp [part,Tiers.answers,Nat.sub_sub_self (le t)]
    intro b
    unfold series
    generalize 4*b-1 = N
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [suffix_record _ _ (le n),ih,List.range_succ,List.flatMap_append,List.flatMap_singleton]
      rfl
  exact back.rev.congr fun _ => List.reverse_reverse _

omit [Alphabet β] in
theorem Edges.Ledger.bound (plan : e.Ledger) (t : ℕ) : e.lengths (t+1) ≤ t+1 := by
  have len := plan.valid.length (t+1) (Nat.succ_pos t)
  rw [answer,List.length_append] at len
  unfold lengths; omega

def Tail (d h : ℕ → ℕ) :=
  (∀ t, h (t+1) ≤ d (t+1)) ∧ Meter series (fun t => h (t+1)) ∧
    Fits series (fun t => h (t+1)*h (t+1))

def edge (c : ℕ) (d : ℕ → ℕ) (n : ℕ) := min (d n) (c*(d n).sqrt)

theorem edge_tail (meter : Meter series (fun t => d (t+1))) (c : ℕ) : Tail d (edge c d) := by
  refine ⟨fun _ => min_le_left ..,meter.min (meter.sqrt.scale c),
    (meter.fits.mul (c*c)).mono fun t => ?_⟩
  refine (Nat.mul_le_mul (min_le_right ..) (min_le_right ..)).trans ?_
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)

def core (A : Advice Unit β) (d h : ℕ → ℕ) (t : ℕ) :=
  (part A d t).take (d (t+1)-h (t+1))

theorem Edges.Ledger.remove (plan : e.Ledger) (cl : A.rt_closed) (paid : Tail e.lengths h) :
    Flat A h ∧ (Flat A e.lengths ↔ Frames series (core A e.lengths h)) := by
  obtain ⟨le,meter,cost⟩ := paid
  have ends : Frames series (part A h) := plan.singles cl meter le cost
  refine ⟨flat_of_frames (fun t => (le t).trans (plan.bound t)) ends,?_⟩
  rw [flat_iff_frames plan.sizes plan.bound]
  refine ⟨fun full => full.take (plan.sizes.sub meter),fun front => (front.append ends).congr ?_⟩
  intro t
  have back : part A h t = (part A e.lengths t).drop (e.lengths (t+1)-h (t+1)) := by
    have := plan.bound t
    have := le t
    rw [part,part,List.drop_drop]
    congr 1
    omega
  rw [core,back,List.take_append_drop]

theorem interior (uniform : A.IsUniformlyLocallySimulatable) :
    ∃ (d : ℕ → ℕ), (∀ t, d (t+1) ≤ t+1) ∧ Meter series (fun t => d (t+1)) ∧
      (∀ h, Tail d h → Flat A h ∧ (A.IsChunked ↔ Frames series (core A d h))) ∧
      (∀ c, Flat A (edge c d)) ∧
      (Fits series (fun t => d (t+1)*d (t+1)) → A.IsChunked) := by
  obtain ⟨I,_,e,plan,_,equiv⟩ := for_ledger uniform
  have run := fun {h} p => plan.remove (h := h) uniform.toRtClosed p
  exact ⟨e.lengths,plan.bound,plan.sizes,
    fun _ paid => ⟨(run paid).1,equiv.trans (run paid).2⟩,
    fun c => (run (edge_tail plan.sizes c)).1,
    fun cost => equiv.mpr (run (h := e.lengths) ⟨fun _ => le_rfl,plan.sizes,cost⟩).1⟩

end CellularAutomata.Advice.Unary
