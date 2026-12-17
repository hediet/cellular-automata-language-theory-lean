import CellularAutomata.proofs.advice_theory.fractional.classes
import CellularAutomata.proofs.advice_theory.local_horizon.prefix_stability

namespace CellularAutomata.Fractional

open LocalHorizon

variable {α β Γ : Type}

/-- At fixed prefix, a finite code determines the output prefix whenever
`k ≥ (1 - 1/D)n`. By default compare words of equal length; the canonical
fractional pipelines even admit one code across different lengths. -/
def Late (A : Advice α Γ) (lengths : ℕ → ℕ → Prop := Eq) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∃ (S : Type) (_ : Fintype S) (code : ℕ → Word α → S),
    ∀ k u v, lengths u.length v.length → k ≤ u.length → D*(u.length-k) ≤ u.length →
      u.take k = v.take k → code k u = code k v → (A u).take k = (A v).take k

/-- The other word can have *any* length. In particular the bound on
late-prefix variation holds jointly over all sufficiently short extensions. -/
abbrev Near (A : Advice α Γ) := Late A (fun _ _ => True)

variable {R : ℕ → ℕ → Prop}

private theorem weaken {a b n k : ℕ} (h : a ≤ b) (h' : b*(n-k) ≤ n) :
    a*(n-k) ≤ n := (Nat.mul_le_mul_right _ h).trans h'

theorem Late.comp [Alphabet α] [Alphabet β] [Alphabet Γ]
    {A : Advice α β} {B : Advice β Γ} (ha : Late A R) (hb : Late B R) :
    Late (A.compose B) R := by
  obtain ⟨a,pa,S,i,f,hf⟩ := ha
  obtain ⟨b,_,T,j,g,hg⟩ := hb
  refine ⟨max a b, by omega, S × T, inferInstance, fun k w => (f k w,g k (A w)), ?_⟩
  intro k u v hn hk hd hp hc
  exact hg k (A u) (A v) (by simpa using hn) (by simpa) (by simpa using weaken (le_max_right a b) hd)
    (hf k u v hn hk (weaken (le_max_left a b) hd) hp (congrArg Prod.fst hc))
    (congrArg Prod.snd hc)

theorem Late.zip [Alphabet α] [Alphabet β] [Alphabet Γ]
    {A : Advice α β} {B : Advice α Γ} (ha : Late A R) (hb : Late B R) :
    Late (A.zip B) R := by
  obtain ⟨a,pa,S,i,f,hf⟩ := ha
  obtain ⟨b,_,T,j,g,hg⟩ := hb
  refine ⟨max a b, by omega, S × T, inferInstance, fun k w => (f k w,g k w), ?_⟩
  intro k u v hn hk hd hp hc
  have h₁ := hf k u v hn hk (weaken (le_max_left a b) hd) hp (congrArg Prod.fst hc)
  have h₂ := hg k u v hn hk (weaken (le_max_right a b) hd) hp (congrArg Prod.snd hc)
  simp only [Advice.zip_apply,List.zip_eq_zipWith,List.take_zipWith,h₁,h₂]

theorem Late.scan [Alphabet α] [Alphabet Γ] (M : FiniteStateTransducer α Γ) :
    Late M.advice R := by
  refine ⟨1, by decide, M.Q, inferInstance, fun k w => M.scanr_reduce (w.drop k), ?_⟩
  intro k u v _ hk _ hp hc
  have split (w : Word α) (h : k ≤ w.length) :
      (M.advice w).take k = M.scanr_q (M.scanr_reduce (w.drop k)) (w.take k) := by
    simpa [List.length_take, min_eq_left h, FiniteStateTransducer.advice] using
      M.scanr_append_take (w.take k) (w.drop k)
  dsimp only at hc
  have size := congrArg List.length hp
  simp only [List.length_take] at size
  rw [split u hk, split v (by omega), hp, hc]

theorem late_scan [Alphabet α] [Alphabet Γ] (M : FiniteStateTransducer α Γ) :
    Late M.advice := Late.scan M

theorem Late.twoStage [Alphabet α] [Alphabet Γ] {A : Advice α Γ} (h : A.IsTwoStageAdvice) :
    Late A R := by
  obtain ⟨T,rfl⟩ := h
  apply Late.comp (A := T.C.advice) _ (Late.scan T.M)
  refine ⟨1,by decide,Unit,inferInstance,fun _ _ => (),?_⟩
  intro k u v _ _ _ hp _
  simp only [CArtTransducer.advice,← T.C.trace_rt_is_causal.prefix,hp]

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

omit [Alphabet α] [Alphabet Γ] in
private theorem visible (e : Bent s A) {n k : ℕ} (h : f.Contains n (s.lengths n))
    (hd : (e.q-1)*f.den*(n-k) ≤ n) : 0 < s.lengths n ∧ s.lengths n ≤ k := by
  have den : 0 < f.den := by have := f.room; omega
  have gap : f.den*(n-k) ≤ n := weaken
    (Nat.le_mul_of_pos_left _ (by have := e.width; omega)) hd
  rw [Nat.mul_sub,Nat.sub_le_iff_le_add] at gap
  have room := Nat.mul_le_mul_right n f.room
  constructor
  · by_contra! hz
    have := h.1
    rw [show s.lengths n = 0 by omega,Nat.mul_zero] at this
    omega
  · apply Nat.le_of_mul_le_mul_left _ den
    rw [Nat.succ_mul] at room
    have := h.2
    omega

/-- Pay for the endpoint code as well as the bounded lookahead. Once the
prefix is late, the marked position is visible there, so equal coded
prefixes force the same cut even on words of different lengths. -/
theorem Bent.late_of_endpoint (e : Bent s A) (marker : Late (endpoint s.lengths α) R) :
    Late A R := by
  obtain ⟨N,hN⟩ := s.inBand
  obtain ⟨D,pos,S,inst,tag,ht⟩ := marker
  let C := N + e.cutoff + (e.κ + e.d + 1)
  refine ⟨max D ((e.q-1)*f.den),by omega,(Fin C → Option α) × S,inferInstance,
    fun k w => (fun j => w[k+j.val]?,tag (k+C) w),?_⟩
  intro k u v hn hk budget hp hc
  have hd := weaken (le_max_right _ _) budget
  have he : u.take (k+C) = v.take (k+C) := by
    apply List.ext_getElem?; intro i
    simp only [List.getElem?_take]
    split
    · by_cases hi : i < k
      · simpa [List.getElem?_take,hi] using congrArg (fun w => w[i]?) hp
      simpa [Nat.add_sub_of_le (by omega : k ≤ i)] using
        congrFun (congrArg Prod.fst hc) ⟨i-k,by omega⟩
    · rfl
  have size := congrArg List.length he
  simp only [List.length_take] at size
  by_cases hsmall : u.length < k+C
  · rw [List.take_of_length_le hsmall.le, List.take_of_length_le (by omega : v.length ≤ k+C)] at he
    rw [he]
  have hcut : e.cutoff ≤ u.length := by unfold C at hsmall; omega
  have hcut' : e.cutoff ≤ v.length := by unfold C at *; omega
  have hb := hN u.length (by unfold C at hsmall; omega)
  have tags := ht (k+C) u v hn (by omega)
    ((Nat.mul_le_mul_left D (show u.length-(k+C) ≤ u.length-k by omega)).trans
      (weaken (le_max_left _ _) budget)) he (congrArg Prod.snd hc)
  obtain ⟨nonzero,inside⟩ := visible e hb hd
  have eq : s.lengths u.length = s.lengths v.length := by
    have key := List.getElem_of_eq tags
      (show s.lengths u.length-1 < ((endpoint s.lengths α u).take (k+C)).length by simp;omega)
    simpa [endpoint,Nat.sub_add_cancel nonzero] using key
  have marked : ((endpoint s.lengths α).annotate u).take (k+C) =
      ((endpoint s.lengths α).annotate v).take (k+C) := by
    simp only [Advice.annotate,List.zip_eq_zipWith,List.take_zipWith,he,tags]
  apply List.ext_getElem (by simp [min_eq_left hk,min_eq_left (show k ≤ v.length by omega)])
  intro i hi _
  have hik : i < k := by simp at hi; omega
  have bound := cone e hb hd hik
  have cut : e.cut u.length (i/e.q) = e.cut v.length (i/e.q) := by simp [Bent.cut,eq]
  have same := comp_eq_take_of_cone e.held ((endpoint s.lengths α).annotate u)
    (e.cut u.length (i/e.q)) (i/e.q) (k+C) (by unfold C; omega)
  rw [marked, ← comp_eq_take_of_cone _ _ _ _ _ (by unfold C; omega),cut] at same
  simp only [List.getElem_take]
  apply Option.some.inj
  rw [← e.read_at_cut u hcut i (by omega),← e.read_at_cut v hcut' i (by omega),cut,same]

theorem Bent.late (e : Bent s A) : Late A := by
  apply e.late_of_endpoint
  refine ⟨1,by decide,Unit,inferInstance,fun _ _ => (),?_⟩
  intro k u v hn _ _ _ _
  simp [endpoint,hn]

theorem Stages.near {m : ℕ} (h : Stages m A) : Near A := by
  induction h with
  | single layer =>
    cases layer with
    | @scan _ _ _ producer M =>
      exact (producer.late_of_endpoint (Late.twoStage (Grid.markerTwoStage _ _))).comp (Late.scan M)
  | comp _ _ ha hb => exact ha.comp hb
  | zip _ _ ha hb => exact ha.zip hb

theorem Stages.late {m : ℕ} (h : Stages m A) : Late A := by
  obtain ⟨D,pos,S,inst,c,bound⟩ := h.near
  exact ⟨D,pos,S,inst,c,fun k u v _ => bound k u v trivial⟩

end CellularAutomata.Fractional
