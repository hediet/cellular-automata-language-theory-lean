import CellularAutomata.proofs.advice_theory.chunks.path

/-!
# A forward tier schedule for the suffix requests

At tier `j` retain `j` witnesses from a common base. A later witness
missed the entire retained prefix of every earlier one. Installations
copy the *previous* lower tier and add today's witness, and are allowed
only when the new cap strictly exceeds the old base. Thus every fresh
cap lies strictly on today's new edge, not at its attachment point.

The decisions at a tier use only its installation dates and comparisons
at lower tiers. The unknown menu is used only to prove termination.
-/

namespace CellularAutomata.Advice.Tiers

variable {β : Type} (y : ℕ → Word β) (c : ℕ)

structure Tier where
  base : ℕ
  time : ℕ → ℕ

def cap (c a i : ℕ) := a - c*(i-a)

def held (u : Tier) (r : ℕ) := (y (u.time r)).take (cap c u.base (u.time r))

abbrev Hit (u : Tier) (n j : ℕ) :=
  ∃ r ∈ Finset.Icc 1 j, held y c u r <+: y n

abbrev Tries (s : ℕ → Tier) (n j : ℕ) :=
  0 < j ∧ ∀ i ∈ Finset.Ico 1 j, ¬Hit y c (s i) n i

abbrev Install (s : ℕ → Tier) (n j : ℕ) :=
  Tries y c s n j ∧ (s j).base < cap c (s (j-1)).base n

variable [DecidableEq β]

def update (s : ℕ → Tier) (n j : ℕ) : Tier :=
  if j = 0 then ⟨n+1,fun _ => 0⟩ else
  if Install y c s n j then
    ⟨(s (j-1)).base,fun r => if r = j then n else (s (j-1)).time r⟩
  else s j

def ledger : ℕ → ℕ → Tier
  | 0,j => ⟨if j = 0 then 1 else 0,fun _ => 0⟩
  | t+1,j => update y c (ledger t) (t+1) j

def before (n : ℕ) := ledger y c (n-1)

def Attempt (n j : ℕ) := 0 < n ∧ Tries y c (before y c n) n j
def Fresh (n j : ℕ) := 0 < n ∧ Install y c (before y c n) n j

variable {y c} {n t j r k K : ℕ}

private theorem write {s : ℕ → Tier} (h : Install y c s n j) :
    update y c s n j =
      ⟨(s (j-1)).base,fun r => if r = j then n else (s (j-1)).time r⟩ := by
  rw [update,ite_eq_right h.1.1.ne',ite_eq_left h]

theorem zero (y : ℕ → Word β) (c t : ℕ) :
    (ledger y c t 0).base = t+1 := by
  cases t <;> simp [ledger,update]

theorem base_time (y : ℕ → Word β) (c j : ℕ) :
    Monotone (fun t => (ledger y c t j).base) := by
  apply monotone_nat_of_le_succ
  intro t
  by_cases h : j = 0
  · simp [h,zero]
  rw [ledger,update,ite_eq_right h]
  split
  next inst => exact inst.2.le.trans (Nat.sub_le ..)
  exact le_rfl

theorem base_order (y : ℕ → Word β) (c t : ℕ) :
    Antitone (fun j => (ledger y c t j).base) := by
  induction t with
  | zero =>
    intro a b le
    simp only [ledger]
    split_ifs <;> omega
  | succ t ih =>
    apply antitone_nat_of_succ_le
    intro j
    refine le_trans ?_ (base_time y c j (Nat.le_succ t))
    have le := ih (Nat.le_succ j)
    rw [ledger,update,ite_eq_right (Nat.succ_ne_zero j)]
    split
    · simp
    exact le

theorem base_le (y : ℕ → Word β) (c t : ℕ) (pos : 0 < j) :
    (ledger y c t j).base ≤ t := by
  induction t with
  | zero => simp [ledger,pos.ne']
  | succ t ih =>
    rw [ledger,update,ite_eq_right pos.ne']
    split
    · exact (base_order y c t (Nat.zero_le (j-1))).trans (zero y c t).le
    exact ih.trans (Nat.le_succ _)

structure Consistent (y : ℕ → Word β) (c t j : ℕ) (u : Tier) : Prop where
  dates : ∀ r, 1 ≤ r → r ≤ j → u.base ≤ u.time r ∧ u.time r ≤ t
  distinct : 0 < u.base → ∀ r k, 1 ≤ r → r < k → k ≤ j → ¬held y c u r <+: y (u.time k)

theorem consistent (y : ℕ → Word β) (c t j : ℕ) :
    Consistent y c t j (ledger y c t j) := by
  induction t generalizing j with
  | zero =>
    constructor
    · intro r lo hi
      simp [ledger,show j ≠ 0 by omega]
    intro a r k lo lt hi
    simp [ledger,show j ≠ 0 by omega] at a
  | succ t ih =>
    by_cases pos : j = 0
    · subst j; constructor <;> intros <;> omega
    rw [ledger]
    by_cases inst : Install y c (ledger y c t) (t+1) j
    · rw [write inst]
      constructor
      · intro r lo hi
        dsimp only
        split
        · exact ⟨(base_order y c t (Nat.zero_le _)).trans (zero y c t).le,le_rfl⟩
        obtain ⟨a,b⟩ := (ih (j-1)).dates r lo (by omega)
        exact ⟨a,b.trans (Nat.le_succ _)⟩
      intro a r k lo lt hi
      simp only [held,ite_eq_right (show r ≠ j by omega)]
      split
      · exact fun pre => inst.1.2 (j-1) (Finset.mem_Ico.mpr (by omega))
          ⟨r,Finset.mem_Icc.mpr (by omega),pre⟩
      exact (ih (j-1)).distinct a r k lo lt (by omega)
    rw [update,ite_eq_right pos,ite_eq_right inst]
    exact ⟨fun i lo hi => let h := (ih j).dates i lo hi
                          ⟨h.1,h.2.trans (Nat.le_succ _)⟩,(ih j).distinct⟩

def Menus (y : ℕ → Word β) (K c : ℕ) :=
  ∀ a, ∃ M : Finset (Word β), M.card ≤ K ∧
    ∀ i ≥ a, ∃ u ∈ M, u <+: y i ∧ cap c a i ≤ u.length

omit [DecidableEq β] in
theorem menus {A : Advice Unit β} (h : A.HasPrefixMenu K c) :
    Menus (fun n => A (List.replicate n ())) K c := by
  intro a
  obtain ⟨M,b,hits⟩ := h (List.replicate a ())
  refine ⟨M,b,fun i le => ?_⟩
  simpa only [← List.replicate_add,Nat.add_sub_of_le le,List.length_replicate,cap]
    using hits (List.replicate (i-a) ())

private theorem last_hit (m : Menus y K c) (a : Attempt y c n K) :
    Hit y c (before y c n K) n K := by
  classical
  let u := before y c n K
  obtain ⟨pos,pk,_⟩ := a
  have times := consistent y c (n-1) K
  by_contra miss
  have active : 0 < u.base := by
    by_contra! z
    apply miss
    refine ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,pk⟩,?_⟩
    change held y c u 1 <+: _
    simp [held,cap,show u.base = 0 by omega]
  let date (r : ℕ) := if r = K+1 then n else u.time r
  obtain ⟨M,size,hit⟩ := m u.base
  let J := Finset.Icc 1 (K+1)
  have get (r) (hr : r ∈ J) : ∃ v ∈ M, v <+: y (date r) ∧ cap c u.base (date r) ≤ v.length := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hr
    apply hit
    unfold date
    split
    · exact (base_le y c (n-1) pk).trans (Nat.sub_le ..)
    exact (times.dates _ lo (by omega)).1
  choose! f mem spec using get
  have diff (i j : ℕ) (hi : i ∈ J) (hj : j ∈ J) (lt : i < j) (eq : f i = f j) : False := by
    obtain ⟨li,ui⟩ := Finset.mem_Icc.mp hi
    obtain ⟨lj,uj⟩ := Finset.mem_Icc.mp hj
    have ⟨pre,len⟩ := spec i hi
    rw [show date i = u.time i from ite_eq_right (by omega)] at pre len
    have sub : held y c u i <+: y (date j) := by
      apply List.IsPrefix.trans _ (spec j hj).1
      rw [← eq,held,List.prefix_iff_eq_take.mp pre]
      exact List.take_prefix_take_left len
    by_cases last : j = K+1
    · rw [show date j = n from ite_eq_left last] at sub
      exact miss ⟨i,Finset.mem_Icc.mpr (by omega),sub⟩
    rw [show date j = u.time j from ite_eq_right last] at sub
    exact times.distinct active i j li lt (by omega) sub
  have le := (Finset.card_le_card_of_injOn f mem (fun i hi j hj eq =>
    le_antisymm (le_of_not_gt fun e => diff j i hj hi e eq.symm)
      (le_of_not_gt fun e => diff i j hi hj e eq))).trans size
  rw [show J = Finset.Icc 1 (K+1) by rfl,Nat.card_Icc] at le
  omega

structure Wins (y : ℕ → Word β) (c K n : ℕ) (w : ℕ × ℕ) : Prop where
  tried : Attempt y c n w.1
  bound : w.1 ≤ K
  index : 1 ≤ w.2 ∧ w.2 ≤ w.1
  prefixOf : held y c (before y c n w.1) w.2 <+: y n

theorem winner (m : Menus y K c) (pos : 0 < K) (hn : 0 < n) :
    ∃ w, Wins y c K n w := by
  have ex : ∃ j, 0 < j ∧ j ≤ K ∧ Hit y c (before y c n j) n j := by
    by_contra miss
    exact miss ⟨K,pos,le_rfl,last_hit m ⟨hn,pos,fun i hi hit =>
      miss ⟨i,(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2.le,hit⟩⟩⟩
  obtain ⟨lo,hi,r,mem,pre⟩ := Nat.find_spec ex
  refine ⟨(Nat.find ex,r),⟨hn,lo,fun i hi' hit => ?_⟩,hi,Finset.mem_Icc.mp mem,pre⟩
  obtain ⟨one,lt⟩ := Finset.mem_Ico.mp hi'
  exact Nat.find_min ex lt ⟨one,lt.le.trans hi,hit⟩

def attachment (y : ℕ → Word β) (c : ℕ) (w : ℕ → ℕ × ℕ) (n : ℕ) :=
  held y c (before y c n (w n).1) (w n).2

def charge (y : ℕ → Word β) (c : ℕ) (w : ℕ → ℕ × ℕ) (n : ℕ) :=
  n - (attachment y c w n).length

variable {w : ℕ → ℕ × ℕ}

theorem held_length (len : ∀ t, (y t).length = t) (lo : 1 ≤ r) (hi : r ≤ j) :
    (held y c (ledger y c t j) r).length =
      cap c (ledger y c t j).base ((ledger y c t j).time r) := by
  rw [held,List.length_take,len]
  exact min_eq_left ((Nat.sub_le ..).trans ((consistent y c t j).dates r lo hi).1)

theorem new_edge (win : Wins y c K n (w n)) (f : Fresh y c n j) :
    (attachment y c w n).length < cap c (before y c n (j-1)).base n := by
  have tried : j ≤ (w n).1 := by
    by_contra! lt
    exact f.2.1.2 _ (Finset.mem_Ico.mpr ⟨win.tried.2.1,lt⟩)
      ⟨_,Finset.mem_Icc.mpr win.index,win.prefixOf⟩
  rw [attachment,held,List.length_take]
  exact ((min_le_left ..).trans ((Nat.sub_le ..).trans
    (base_order y c (n-1) tried))).trans_lt f.2.2

theorem edge_size (len : ∀ t, (y t).length = t) (win : Wins y c K n (w n)) :
    0 < charge y c w n ∧ charge y c w n ≤ (c+1)*(n-(before y c n (w n).1).base) := by
  let u := before y c n (w n).1
  let i := u.time (w n).2
  have h : u.base ≤ i ∧ i ≤ n-1 :=
    (consistent y c (n-1) _).dates _ win.index.1 win.index.2
  have bound := Nat.mul_le_mul_left c (show i-u.base ≤ n-u.base by omega)
  have pos := win.tried.1
  rw [charge,attachment,before,held_length len win.index.1 win.index.2]
  change 0 < n - cap c u.base i ∧ n - cap c u.base i ≤ (c+1)*(n-u.base)
  rw [cap,Nat.succ_mul]
  omega

def age (y : ℕ → Word β) (c j n : ℕ) := n-(before y c n j).base

private theorem younger {m : ℕ} (tried : Attempt y c n (j+1)) (lt : n < m) :
    age y c (j+1) m ≤ m-n + (c+1)*age y c j n := by
  have after : cap c (before y c n j).base n ≤ (ledger y c n (j+1)).base := by
    have hn := tried.1
    have eq : ledger y c n (j+1) = update y c (before y c n) n (j+1) := by
      cases n with
      | zero => omega
      | succ n => rfl
    rw [eq,update,ite_eq_right (Nat.succ_ne_zero _)]
    split
    · exact Nat.sub_le ..
    next miss => exact le_of_not_gt fun h => miss ⟨tried.2,h⟩
  have bound : cap c (before y c n j).base n ≤ (before y c m (j+1)).base :=
    after.trans (base_time y c (j+1) (by omega))
  rw [cap] at bound
  rw [age,age,Nat.succ_mul]
  omega

variable {p : ℕ}

def Covering (y : ℕ → Word β) (c p j n : ℕ) :=
  Attempt y c n j ∧ p ≤ n ∧ (c+1)^j*(n-p) < age y c j n

/-- Every covering attempt other than the last covers the same
point at the previous tier. No assumptions on spacing are needed. -/
private theorem promote {m : ℕ} (a : Covering y c p (j+1) n)
    (b : Covering y c p (j+1) m) (lt : n < m) :
    Covering y c p j n := by
  have up := younger a.1 lt
  have pn := a.2.1
  have big := b.2.2
  rw [pow_succ',show m-p = m-n+(n-p) by omega,Nat.mul_add] at big
  have pad : m-n ≤ (c+1)*(c+1)^j*(m-n) := Nat.le_mul_of_pos_left _ (by positivity)
  have lower : (c+1)^j*(n-p) < age y c j n := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (c+1))
    rw [← Nat.mul_assoc]
    omega
  have pos : 0 < j := by
    have h := a.1.1
    by_contra! z
    rw [age,before,show j = 0 by omega,zero] at lower
    omega
  refine ⟨⟨a.1.1,pos,fun i hi => a.1.2.2 i ?_⟩,pn,lower⟩
  exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)⟩

theorem attempt_width (s : Finset ℕ) (all : ∀ n ∈ s, Covering y c p j n) :
    s.card ≤ j := by
  induction j generalizing s with
  | zero =>
    exact (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      fun n hn => (all n hn).1.2.1.false)).le
  | succ j ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simp
    let m := s.max' ne
    have mem : m ∈ s := s.max'_mem ne
    have small := ih (s.erase m) fun n hn => by
      obtain ⟨diff,old⟩ := Finset.mem_erase.mp hn
      exact promote (all _ old) (all _ mem) (lt_of_le_of_ne (s.le_max' n old) diff)
    rw [Finset.card_erase_of_mem mem] at small
    omega

def rate (c K : ℕ) := (c+1)^(K+1)

theorem width (len : ∀ t, (y t).length = t) (wins : ∀ n, 0 < n → Wins y c K n (w n))
    (p : ℕ) (s : Finset ℕ)
    (live : ∀ n ∈ s, p ≤ n ∧ rate c K*(n-p) < charge y c w n) : s.card ≤ K*K := by
  have won (n) (hn : n ∈ s) : Wins y c K n (w n) := by
    have lt := (live n hn).2
    unfold charge at lt
    exact wins n (by omega)
  refine le_trans (Finset.card_le_mul_card_image_of_maps_to (f := fun n => (w n).1)
    (s := s) (t := Finset.Icc 1 K) (fun n hn =>
      Finset.mem_Icc.mpr ⟨(won n hn).tried.2.1,(won n hn).bound⟩) K ?_) (by simp)
  intro j hj
  have le := (Finset.mem_Icc.mp hj).2
  refine le_trans (attempt_width (y := y) (c := c) (p := p) _ ?_) le
  intro n hn
  obtain ⟨old,rfl⟩ := Finset.mem_filter.mp hn
  obtain ⟨pn,due⟩ := live n old
  have gap := due.trans_le (edge_size len (won n old)).2
  refine ⟨(won n old).tried,pn,?_⟩
  rw [rate,pow_succ',Nat.mul_assoc] at gap
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) le))
    (lt_of_mul_lt_mul_left gap (Nat.zero_le _))

theorem total (len : ∀ t, (y t).length = t) (wins : ∀ n, 0 < n → Wins y c K n (w n))
    (N : ℕ) : ∑ n ∈ Finset.range (N+1), charge y c w n ≤ rate c K*(N*(K*K)) := by
  have pos : 0 < rate c K := by unfold rate; positivity
  obtain ⟨r,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have h := width len wins
  rw [eq] at h ⊢
  exact Suffixes.total_of_width _ (fun _ => Nat.sub_le ..) h N

end CellularAutomata.Advice.Tiers
