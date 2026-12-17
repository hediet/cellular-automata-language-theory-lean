import CellularAutomata.proofs.advice_theory.intervals.engine

namespace CellularAutomata.Intervals.Strip

open CellAutomaton AsyncHalfLine MarkedPrefix LT LocalHorizon

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {F : Advice α Γ}
  {q : ℕ} [NeZero q] (hq : 2 ≤ q) (hF : F.IsLtAdvice)

abbrev inner (q : ℕ) [NeZero q] {F : Advice α Γ} (hF : F.IsLtAdvice) :
    CellAutomaton (Fin q → Option α) (Fin q → Option Γ) :=
  (PackedTransform.speedup q hF).C

theorem exterior {u : Word α} {l a M : ℕ} (cover : Cover q l u.length a M)
    (z : ℤ) (hz : z < 0 ∨ (M:ℤ) ≤ z) :
    initial (inner q hF) u l a z = dead (inner q hF) := by
  apply congrArg (inner q hF).embed
  funext i
  change word_to_config u (z*q+i+((a:ℤ)*q-l)) = none
  have hq' : (0:ℤ) ≤ q := by omega
  have hout : ¬(0 ≤ z*q+i+((a:ℤ)*q-l) ∧ z*q+i+((a:ℤ)*q-l) < u.length) := by
    rcases hz with h|h
    · have hf : (a:ℤ)*q ≤ l := by exact_mod_cast cover.first
      have hm := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) hq'
      rw [neg_one_mul] at hm
      omega
    · have hf : (l:ℤ)+u.length ≤ ((a:ℤ)+M)*q := by exact_mod_cast cover.final
      rw [add_mul] at hf
      have hm := mul_le_mul_of_nonneg_right h hq'
      omega
  simp [word_to_config,hout]

theorem generation {u : Word α} {l a r : ℕ} (i : Fin q)
    (lo : l ≤ (a+r)*q+i.val) (hi : (a+r)*q+i.val < l+u.length) (k : ℕ) :
    ((inner q hF).comp ⦋SpeedupKx.compress q (shifted u l a q)⦌ k r) i =
      if hF.c*u.length ≤ q*k then some ((F u)[(a+r)*q+i.val-l]'(by simp;omega))
      else none := by
  let n := (a+r)*q+i.val-l
  let D := StableTransform.C hF
  unfold inner
  rw [(PackedTransform.speedup q hF).spec]
  change D.project (D.nextt (fun z => D.embed_config (word_to_config u) (z+((a:ℤ)*q-l)))
    (q*k) ((r:ℤ)*q+i)) = _
  rw [← nextt_shift D (D.embed_config (word_to_config u))]
  have pos : (r:ℤ)*q+i+((a:ℤ)*q-l) = n := by
    unfold n
    rw [Int.natCast_sub lo]; push_cast; ring
  rw [pos]
  have hn : (n:ℤ) ∈ u.range := by simp [Word.range,n];omega
  change D.comp u (q*k) n = _
  rw [StableTransform.spec hF u (by omega) _ _ hn]
  simp [StableTransform.outputAt,n]

def slot (blank : Γ) (x : Option (Block α q) × (Fin q → State (inner q hF).Q))
    (i : Fin q) : Option Γ :=
  x.1.bind fun B => if (B i).isSome then
    (AsyncHalfLine.output (inner q hF).project (fun _ => none) (x.2 i)) i
    else some blank

def slots (hq : 2 ≤ q) (blank : Γ) :=
  (engine (inner q hF) hq).map_project (slot hF blank)

include hq in
theorem active {w : Word (Letter α)} (hne : w ≠ []) {u : Word α} {l a M r : ℕ}
    (s : Segment w l u) (cover : Cover q l u.length a M)
    (blank : Γ) (i : Fin q) (hr : r < M)
    (lo : l ≤ (a+r)*q+i.val) (hi : (a+r)*q+i.val < l+u.length) (t : ℕ) :
    (slots hF hq blank).comp w t (↑(a+r : ℕ)) i =
      if hF.c*u.length+q ≤ q * FiniteStrip.height M (release q a) t r
      then some ((F u)[(a+r)*q+i.val-l]'(by simp;omega)) else none := by
  let C := inner q hF
  rw [slots,comp_of_map_project]
  unfold slot
  rw [header C hq hne]
  by_cases early : t < release q a r
  · rw [FiniteStrip.height_eq_zero_of_lt _ _ _ _ early,Nat.mul_zero,
      ite_eq_right (show ¬arrival q (a+r) ≤ t from Nat.not_le_of_lt early),ite_eq_right (by omega)]
    rfl
  rw [ite_eq_left (show arrival q (a+r) ≤ t from Nat.le_of_not_lt early)]
  simp only [Option.bind_some,s.entry i lo hi,Option.isSome_some,ite_true]
  change (AsyncHalfLine.output C.project (fun _ => none)
    (((engine C hq).nextt w t (↑(a+r : ℕ))).2 i)) i = _
  rw [lane C hq hne s cover t r i hr lo hi]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (mt (FiniteStrip.height_zero_iff M (release q a) t r).mp early)
  have hd : C.dead (dead C) := speedupKx_embed_const_dead (PackedTransform.speedup q hF)
    none (StableTransform.border_dead hF)
  rw [FiniteStrip.run_at_generation_eq_nextt C (dead C) hd _ M
    (exterior hF cover) _ _ _ _ hr hk,hk]
  change (C.comp ⦋SpeedupKx.compress q (shifted u l a q)⦌ k r) i = _
  rw [generation hF i lo hi]
  simp [Nat.mul_succ]

end CellularAutomata.Intervals.Strip
