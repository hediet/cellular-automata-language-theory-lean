import CellularAutomata.proofs.advice_theory.fractional.classes
import CellularAutomata.proofs.advice_theory.local_horizon.prefix_stability

namespace CellularAutomata.Fractional

open LocalHorizon

variable {α β Γ : Type}

/-- At fixed length and fixed prefix, a finite code determines the output
prefix whenever `k ≥ (1 - 1/D)n`. The code itself may inspect the whole word. -/
def Late (A : Advice α Γ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∃ (S : Type) (_ : Fintype S) (code : ℕ → Word α → S),
    ∀ k u v, u.length = v.length → k ≤ u.length → D*(u.length-k) ≤ u.length →
      u.take k = v.take k → code k u = code k v → (A u).take k = (A v).take k

private theorem weaken {a b n k : ℕ} (h : a ≤ b) (h' : b*(n-k) ≤ n) :
    a*(n-k) ≤ n := (Nat.mul_le_mul_right _ h).trans h'

theorem Late.comp [Alphabet α] [Alphabet β] [Alphabet Γ]
    {A : Advice α β} {B : Advice β Γ} (ha : Late A) (hb : Late B) :
    Late (A.compose B) := by
  obtain ⟨a,pa,S,i,f,hf⟩ := ha
  obtain ⟨b,_,T,j,g,hg⟩ := hb
  refine ⟨max a b, by omega, S × T, inferInstance, fun k w => (f k w,g k (A w)), ?_⟩
  intro k u v hn hk hd hp hc
  exact hg k (A u) (A v) (by simpa) (by simpa) (by simpa using weaken (le_max_right a b) hd)
    (hf k u v hn hk (weaken (le_max_left a b) hd) hp (congrArg Prod.fst hc))
    (congrArg Prod.snd hc)

theorem Late.zip [Alphabet α] [Alphabet β] [Alphabet Γ]
    {A : Advice α β} {B : Advice α Γ} (ha : Late A) (hb : Late B) :
    Late (A.zip B) := by
  obtain ⟨a,pa,S,i,f,hf⟩ := ha
  obtain ⟨b,_,T,j,g,hg⟩ := hb
  refine ⟨max a b, by omega, S × T, inferInstance, fun k w => (f k w,g k w), ?_⟩
  intro k u v hn hk hd hp hc
  have h₁ := hf k u v hn hk (weaken (le_max_left a b) hd) hp (congrArg Prod.fst hc)
  have h₂ := hg k u v hn hk (weaken (le_max_right a b) hd) hp (congrArg Prod.snd hc)
  apply List.ext_getElem (by simp [hn])
  intro i hi _
  have hik : i < k := by simp at hi; omega
  have ha' := congrArg (fun w => w[i]?) h₁
  have hb' := congrArg (fun w => w[i]?) h₂
  simp [hik, hik.trans_le hk,
    show i < v.length by omega] at ha' hb'
  simp [Advice.zip,ha',hb']

theorem late_scan [Alphabet α] [Alphabet Γ] (M : FiniteStateTransducer α Γ) :
    Late M.advice := by
  refine ⟨1, by decide, M.Q, inferInstance, fun k w => M.scanr_reduce (w.drop k), ?_⟩
  intro k u v hn hk _ hp hc
  have split (w : Word α) (h : k ≤ w.length) :
      (M.advice w).take k = M.scanr_q (M.scanr_reduce (w.drop k)) (w.take k) := by
    simpa [List.length_take, min_eq_left h, FiniteStateTransducer.advice] using
      M.scanr_append_take (w.take k) (w.drop k)
  dsimp only at hc
  rw [split u hk, split v (by omega), hp, hc]

variable {f : Band} {s : Selector f} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}

omit [Alphabet α] [Alphabet Γ] in
private theorem cone (e : Bent s A) {n k i : ℕ} (h : f.Contains n (s.lengths n))
    (hd : (e.q-1)*f.den*(n-k) ≤ n) (hi : i < k) :
    i/e.q + e.cut n (i/e.q) < k + (e.κ + e.d + 1) := by
  have hq := e.width
  have hden : 0 < f.den := by have := f.room; omega
  have hdiv := Nat.mul_div_le i e.q
  have he : (e.q-1)*(i/e.q) + i/e.q = e.q*(i/e.q) := by
    rw [← Nat.succ_mul, show (e.q-1).succ = e.q by omega]
  unfold Bent.cut
  rcases le_total (e.d * packetCount e.q (s.lengths n)) ((e.q-1)*(i/e.q)) with hl|hl
  · rw [max_eq_left hl]; omega
  rw [max_eq_right hl]
  have hs := Nat.mul_le_mul_right n e.slack
  have ht := Nat.mul_le_mul_left e.d h.2.le
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add] at hd
  have linear : e.d * s.lengths n ≤ (e.q-1)*k := by
    apply Nat.le_of_mul_le_mul_left _ hden
    nlinarith only [hs,ht,hd]
  have round : e.q * packetCount e.q (s.lengths n) ≤ s.lengths n + e.q := by
    by_cases hz : s.lengths n = 0
    · simp [packetCount,hz]
    rw [packetCount_of_pos _ _ (by omega), Nat.mul_add_one]
    have := Nat.mul_div_le (s.lengths n-1) e.q
    omega
  have bound : i/e.q + e.d * packetCount e.q (s.lengths n) ≤ k + e.d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < e.q by omega)
    have eq : (e.q-1)*k + k = e.q*k := by
      rw [← Nat.succ_mul, show (e.q-1).succ = e.q by omega]
    nlinarith only [hdiv,hi,eq,linear,Nat.mul_le_mul_left e.d round]
  omega

theorem Bent.late (e : Bent s A) : Late A := by
  obtain ⟨N,hN⟩ := s.inBand
  let C := N + e.cutoff + (e.κ + e.d + 1)
  refine ⟨(e.q-1)*f.den, Nat.mul_pos (by have := e.width; omega)
    (by have := f.room; omega), Fin C → Option α, inferInstance,
    fun k w j => w[k+j.val]?, ?_⟩
  intro k u v hn hk hd hp hc
  have he : u.take (k+C) = v.take (k+C) := by
    apply List.ext_getElem?; intro i
    simp only [List.getElem?_take]
    split
    · by_cases hi : i < k
      · simpa [List.getElem?_take,hi] using congrArg (fun w => w[i]?) hp
      simpa [Nat.add_sub_of_le (by omega : k ≤ i)] using congrFun hc ⟨i-k,by omega⟩
    · rfl
  by_cases hsmall : u.length ≤ k+C
  · rw [List.take_of_length_le hsmall, List.take_of_length_le (by omega : v.length ≤ k+C)] at he
    rw [he]
  have hcut : e.cutoff ≤ u.length := by unfold C at hsmall; omega
  have hb := hN u.length (by unfold C at hsmall; omega)
  have marked : ((endpoint s.lengths α).annotate u).take (k+C) =
      ((endpoint s.lengths α).annotate v).take (k+C) := by
    apply List.ext_getElem (by simp [Advice.annotate,hn])
    intro i hi _
    have hi' : i < (u.take (k+C)).length := by simpa [Advice.annotate] using hi
    have key := List.getElem_of_eq he hi'
    simp only [List.getElem_take] at key
    simp [Advice.annotate,endpoint,key,hn]
  apply List.ext_getElem (by simp [hn])
  intro i hi _
  have hik : i < k := by simp at hi; omega
  have bound := cone e hb hd hik
  have same := comp_eq_take_of_cone e.held ((endpoint s.lengths α).annotate u)
    (e.cut u.length (i/e.q)) (i/e.q) (k+C) (by unfold C; omega)
  rw [marked, ← comp_eq_take_of_cone _ _ _ _ _ (by unfold C; omega), hn] at same
  simp only [List.getElem_take]
  apply Option.some.inj
  rw [← e.read_at_cut u hcut i (by omega), ← e.read_at_cut v (by omega) i (by omega), hn, same]

theorem Stages.late {m : ℕ} (h : Stages m A) : Late A := by
  induction h with
  | single layer =>
    cases layer with
    | scan producer M => exact producer.late.comp (late_scan M)
  | comp _ _ ha hb => exact ha.comp hb
  | zip _ _ ha hb => exact ha.zip hb

end CellularAutomata.Fractional
