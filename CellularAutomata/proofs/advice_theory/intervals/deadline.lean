import CellularAutomata.proofs.advice_theory.intervals.simulation
import CellularAutomata.proofs.advice_theory.local_horizon.fusion.deadline

namespace CellularAutomata.Intervals

open CellAutomaton AsyncHalfLine MarkedPrefix LT LocalHorizon

/-- Every active position belongs to an isolated segment whose length is
at most `D` times the remaining *global* tail plus `K`. Inactive positions
are blank. No alignment, minimum length or bound on the segment count. -/
def Plan {α Γ : Type} (D K : ℕ) (F : Advice α Γ) (blank : Γ)
    (w : Word (Letter α)) (y : Word Γ) : Prop :=
  ∀ i, i < w.length →
    (w[i]? = some none ∧ y[i]? = some blank) ∨
    ∃ l u, Segment w l u ∧ l ≤ i ∧ i < l+u.length ∧ l+u.length ≤ w.length ∧
      u.length ≤ D*(w.length-(l+u.length))+K ∧ y[i]? = (F u)[i-l]?

namespace Strip

variable {q D K : ℕ}

def startup (q c K : ℕ) := q+c*(K+2)
def deadline (q c K n : ℕ) := startup q c K+(q-1)*packetCount q n

theorem cover_at (hq : 2 ≤ q) {l m p : ℕ} (i : Fin q)
    (lo : l ≤ p*q+i.val) (hi : p*q+i.val < l+m) :
    ∃ a M r, Cover q l m a M ∧ p = a+r ∧ r < M := by
  have pos : 0 < q := by omega
  let a := l/q
  let b := (l+m-1)/q
  have ha : a ≤ p := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr
    (by rw [Nat.succ_mul];omega))
  have hb : p ≤ b := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  refine ⟨a,b+1-a,p-a,?_,by omega,by omega⟩
  have hf := Nat.div_mul_le_self l q
  have hf' := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (l/q))
  have he := Nat.div_mul_le_self (l+m-1) q
  have he' := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((l+m-1)/q))
  rw [Nat.succ_mul] at hf' he'
  refine ⟨hf,hf',?_,?_⟩ <;>
    rw [show a+(b+1-a) = b+1 by omega,Nat.succ_mul] <;> unfold b <;> omega

theorem budget (hq : 2 ≤ q) {c n l m a M : ℕ} (wide : c*D ≤ q-1)
    (cover : Cover q l m a M) (fit : l+m ≤ n) (slack : m ≤ D*(n-(l+m))+K)
    (r : ℕ) (hr : r < M) :
    release q a r+c*M ≤ deadline q c K n := by
  have hn := Fusion.length_le_packetCount_mul q n (by omega)
  have htail : n-(l+m)+(a+r)*q ≤ q*packetCount q n := by
    have h := Nat.mul_le_mul_right q (show a+r+1 ≤ a+M by omega)
    rw [Nat.succ_mul] at h
    have := cover.final'
    omega
  have hm : M*q ≤ m+2*q := by
    have h := cover.final'
    rw [Nat.add_mul] at h
    have := cover.first'
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
  unfold deadline startup release arrival
  nlinarith only [Nat.mul_le_mul_left c hm,Nat.mul_le_mul_left c slack,
    Nat.mul_le_mul_right (n-(l+m)) wide,Nat.mul_le_mul_left (q-1) htail,
    Nat.mul_le_mul_left (c*K) (show 1 ≤ q by omega)]

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {F : Advice α Γ}
    [NeZero q] (hq : 2 ≤ q) (hF : F.IsLtAdvice) {blank : Γ}
    {w : Word (Letter α)} {y : Word Γ}

theorem slot_ready (wide : hF.c*D ≤ q-1) (plan : Plan D K F blank w y)
    (len : y.length = w.length) (hne : w ≠ []) (p : ℕ) (i : Fin q) :
    ∃ τ, τ ≤ max (arrival q p) (deadline q hF.c K w.length) ∧
      ∀ t, (slots hF hq blank).comp w t p i =
        if τ ≤ t then some (y[p*q+i.val]?.getD blank) else none := by
  have skip (hb : block q w p i = none) (hy : y[p*q+i.val]?.getD blank = blank) :
      ∀ t, (slots hF hq blank).comp w t p i =
        if arrival q p ≤ t then some (y[p*q+i.val]?.getD blank) else none := by
    intro t
    rw [slots,comp_of_map_project,slot,header _ hq hne,hy]
    split <;> simp [hb]
  by_cases hin : p*q+i.val < w.length
  case neg =>
    refine ⟨_,le_max_left _ _,skip ?_ ?_⟩
    · simp [block,List.getElem?_eq_none (by omega : w.length ≤ p*q+i.val)]
    · simp [List.getElem?_eq_none (by omega : y.length ≤ p*q+i.val)]
  rcases plan _ hin with ⟨hb,hy⟩|⟨l,u,s,lo,hi,fit,slack,hy⟩
  · exact ⟨_,le_max_left _ _,skip (by simp [block,hb]) (by simp [hy])⟩
  obtain ⟨a,M,r,cover,rfl,hr⟩ := cover_at hq i lo hi
  let R := release q a
  let T := deadline q hF.c K w.length
  have paid (z : ℕ) (hz : z < M) : R z+hF.c*M ≤ T :=
    budget hq wide cover fit slack z hz
  have ready : hF.c*u.length+q ≤ q*FiniteStrip.height M R T r := by
    have h := FiniteStrip.height_uniform_completion M R (T-hF.c*M) (hF.c*M) r hr
      (fun z hz => by have := paid z hz;omega)
    rw [Nat.sub_add_cancel (by have := paid r hr;omega)] at h
    have hm : u.length ≤ M*q := by
      have h' := cover.final
      rw [Nat.add_mul] at h'
      have := cover.first
      omega
    nlinarith only [Nat.mul_le_mul_left q h,Nat.mul_le_mul_left hF.c hm]
  obtain ⟨τ,_,ht,eq⟩ := exists_ready_time (fun t => q*FiniteStrip.height M R t r)
    0 T (hF.c*u.length+q)
    (fun _ _ h => Nat.mul_le_mul_left _ (FiniteStrip.height_mono_time M R r h))
    (by omega) (by intros;omega) ready
  refine ⟨τ,ht.trans (le_max_right _ _),?_⟩
  intro t
  rw [active hq hF hne s cover blank i hr lo hi,hy,
    List.getElem?_eq_getElem (by simp;omega : (a+r)*q+i.val-l < (F u).length)]
  simp only [R] at eq
  simp only [eq,Option.getD_some]

end Strip
end CellularAutomata.Intervals
