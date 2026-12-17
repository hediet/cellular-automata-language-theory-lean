import CellularAutomata.proofs.advice_theory.fuel.dyadic
import CellularAutomata.proofs.advice_theory.fuel.recurrence
import CellularAutomata.proofs.advice_theory.fractional.late
import CellularAutomata.proofs.advice_theory.fractional.restarts

/-!
# Length alone defeats all finite fractional pipelines

A single preparation selects a recurrent program. Its fuel is the
distance past the last power of two. For any finite set of patterns
choose the fuel amounts first, then move the whole experiment arbitrarily
far to the right, without changing those amounts.
-/

namespace CellularAutomata.Fuel

open Fractional MarkedPrefix

def LengthOnly {α Γ : Type} (A : Advice α Γ) : Prop :=
  ∀ u v : Word α, u.length = v.length → A u = A v

variable {α Γ : Type} [Alphabet α] [Alphabet Γ]

/-- Every pattern occurs at arbitrarily large offsets, throughout a
prescribed block of offsets, at *every* dyadic scale where they fit.
The output window begins at zero-based position `2^e`. -/
def FullLengths (A : Advice α Bool) (d : ℕ → ℕ) : Prop :=
  ∀ v : Word Bool, ∀ N, ∃ s ≥ N, ∀ t, s ≤ t → t ≤ s+d s →
    ∀ e : ℕ, t < 2^e → ∀ w : Word α, w.length = 2^e+t →
      ((A w).drop (2^e)).take v.length = v

variable {A : Advice α Bool} {d : ℕ → ℕ}

theorem FullLengths.not_near (h : FullLengths A d) : ¬ Near A := by
  rintro ⟨D,_,S,inst,c,bound⟩
  let k := Fintype.card S
  choose s ge fill using fun v : Fin k → Bool => h (List.ofFn v) k
  let t := Finset.univ.sup s
  let e := t+D*t
  have room : t+D*t < 2^e := Nat.lt_two_pow_self
  let w := fun v => List.replicate (2^e+s v) (default : α)
  have le (v) : s v ≤ t := Finset.le_sup (Finset.mem_univ v)
  have len (v) : (w v).length = 2^e+s v := List.length_replicate
  have pref (v) : (w v).take (2^e+k) = List.replicate (2^e+k) default := by
    have := ge v
    simp [w, List.take_replicate,min_eq_left (show 2^e+k ≤ 2^e+s v by omega)]
  have read (v) : ((A (w v)).drop (2^e)).take k = List.ofFn v := by
    have := le v
    simpa using fill v (s v) le_rfl (Nat.le_add_right _ _) e (by omega) (w v) (len v)
  have inj : Function.Injective (fun v => c (2^e+k) (w v)) := by
    intro u v eq
    have fit : D*((w u).length-(2^e+k)) ≤ (w u).length := by
      rw [len]
      have := le u
      exact (Nat.mul_le_mul_left D (show 2^e+s u-(2^e+k) ≤ t by omega)).trans (by omega)
    have same := bound _ (w u) (w v) trivial (by rw [len]; exact Nat.add_le_add_left (ge u) _)
      fit ((pref u).trans (pref v).symm) eq
    have window := congrArg (List.drop (2^e)) same
    rw [List.drop_take,List.drop_take,Nat.add_sub_cancel_left,read,read] at window
    exact List.ofFn_injective window
  have size := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at size
  exact (Nat.lt_two_pow_self (n := k)).not_ge size

theorem FullLengths.not_fractional (h : FullLengths A d) : A ∉ finiteStageAdvices α Bool :=
  fun ⟨_,hs⟩ => h.not_near hs.near

/-- The late patterns do not interfere with a prescribed computation
at every *fixed* coordinate, starting with coordinate zero. -/
theorem restartable_tape_with (α : Type) [Alphabet α] (hd : Computable d)
    {f : ℕ × ℕ → Bool} (hf : Computable f) :
    ∃ A : Advice α Bool, WithRestarts A ∧ A.IsThreeStage ∧ LengthOnly A ∧ FullLengths A d ∧
      ∀ i b, (∃ N, ∀ t ≥ N, f (i,t) = b) → FixedBit A i b := by
  let band : Band := ⟨1,2,4,by decide,by decide⟩
  obtain ⟨F,⟨rt⟩,univ,settles⟩ := Tape.realize_with hf
  let B := prefixTransform band.selector.lengths F false
  have each := Fields.band_threeStage band rt.toLtAdvice false
  have cl := (prefixLT band rt.toLtAdvice false).rt_closed
  obtain ⟨r,_,reach⟩ := (univ.restrict band).recurrence cl (d := fun _ s => d s) (hd.comp .snd)
  have full : FullLengths (Dyadic.replay B r α) d := by
    intro v N
    obtain ⟨s,hs,fill⟩ := reach v (N+r)
    refine ⟨s,by omega,fun t lo hi e ht w hw => ?_⟩
    rw [Dyadic.spec B hw ht (by omega : r+1 ≤ 2^e)]
    exact fill _ (by simpa) (by simpa)
  have job : B ∈ prefixLTAdvices band Bool Bool := ⟨F,false,⟨rt.toLtAdvice⟩,rfl⟩
  have program : WithRestarts (Dyadic.replay B r α) :=
    .comp (.twoStage ⟨_,rfl⟩) (.restart job)
  exact ⟨_,program,Dyadic.threeStage each r α,fun _ _ => Dyadic.length_only B r,full,
    fun i b h => Dyadic.fixed ((settles i b h).restrict band) r⟩

theorem length_tape_with (α : Type) [Alphabet α] (hd : Computable d)
    {f : ℕ × ℕ → Bool} (hf : Computable f) :
    ∃ A : Advice α Bool, A.IsThreeStage ∧ LengthOnly A ∧ FullLengths A d ∧
      ∀ i b, (∃ N, ∀ t ≥ N, f (i,t) = b) → FixedBit A i b := by
  obtain ⟨A,_,spec⟩ := restartable_tape_with α hd hf
  exact ⟨A,spec⟩

theorem length_tape (α : Type) [Alphabet α] (hd : Computable d) :
    ∃ A : Advice α Bool, A.IsThreeStage ∧ LengthOnly A ∧ FullLengths A d ∧
      A ∉ finiteStageAdvices α Bool := by
  obtain ⟨A,stage,len,full,_⟩ := length_tape_with α hd (Computable.const false)
  exact ⟨A,stage,len,full,full.not_fractional⟩

/-- No lower bound on the size of the input alphabet is needed. -/
theorem restartable_strict (α : Type) [Alphabet α] (hΓ : 2 ≤ Fintype.card Γ) :
    ∃ A : Advice α Γ, WithRestarts A ∧ A.IsThreeStage ∧ LengthOnly A ∧
      A ∉ finiteStageAdvices α Γ := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool ≤ Fintype.card Γ by simpa)
  obtain ⟨B,program,stage,len,full,_⟩ :=
    restartable_tape_with α (Computable.const 0) (Computable.const false)
  refine ⟨_,program.map f,stage.map f,fun u v h => by simp [len u v h],?_⟩
  rintro ⟨_,hs⟩
  obtain ⟨D,pos,S,inst,c,bound⟩ := hs.near
  apply full.not_near
  refine ⟨D,pos,S,inst,c,fun k u v h le late eq same => ?_⟩
  apply List.map_injective_iff.mpr f.injective
  simpa only [Advice.map_apply,List.map_take] using bound k u v h le late eq same

theorem length_strict (α : Type) [Alphabet α] (hΓ : 2 ≤ Fintype.card Γ) :
    ∃ A : Advice α Γ, A.IsThreeStage ∧ LengthOnly A ∧ A ∉ finiteStageAdvices α Γ := by
  obtain ⟨A,_,spec⟩ := restartable_strict α hΓ
  exact ⟨A,spec⟩

end CellularAutomata.Fuel
