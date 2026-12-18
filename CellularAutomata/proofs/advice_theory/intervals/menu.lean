import CellularAutomata.proofs.advice_theory.intervals.sharp
import CellularAutomata.proofs.advice_theory.chunks.witnesses

/-!
# A single binary test for prefix menus on independent intervals

Two constant probes recover the boundary flags. If those agree but
two jobs differ at an early position, they have the same start and
different ends beyond the observed flags. In a bounded sample one
additional binary track distinguishes all such pairs simultaneously.
The menu for marked reversal therefore controls the actual jobs, not
just their flags. Tail slack ensures the data for these jobs are known.
-/

namespace CellularAutomata.Intervals.Schedule

variable {σ α Γ : Type} {K c D : ℕ} (S : Schedule σ)

/-- A pair must agree on the *whole* job containing each required
position, even if the observed part of its flags has no end marker. -/
def JobSamples (c : ℕ) : Prop :=
  ∃ K h : ℕ, ∀ (p : Word σ) (f : Fin (K+1) → Word σ), (∀ i, p <+: f i) →
    ∃ i j, i ≠ j ∧ ∀ a,
      a+h < max (p.length - c*((f i).length-p.length))
                (p.length - c*((f j).length-p.length)) →
      S.job (f i) a = S.job (f j) a

private theorem fits {k : ℕ}
    (slack : ∀ w i l m, S.job w i = some (l,m) → m ≤ c*(w.length-(l+m))+k)
    {w : Word σ} {a l m r : ℕ} (job : S.job w a = some (l,m))
    (early : a+k+c*(w.length-r) < r) : l+m ≤ r := by
  by_contra! late
  have := (S.valid job).1
  have := slack w a l m job
  have := Nat.mul_le_mul_left c (Nat.sub_le_sub_left late.le w.length)
  omega

private theorem same_piece {p x : Word (σ × α)} {l m : ℕ} (pre : p <+: x)
    (fit : l+m ≤ p.length) : piece x l m = piece p l m := by
  obtain ⟨s,rfl⟩ := pre
  rw [piece,piece,List.take_drop,List.take_drop,List.map_append,
    List.take_append_of_le_length (by simpa using fit)]

theorem menu_of_jobs [Finite Γ] (jobs : S.JobSamples c) (room : S.SlackAt c)
    (F : Advice α Γ) (b : Γ) : ∃ K, (S.run F b).HasPrefixMenu K c := by
  obtain ⟨K,h,sample⟩ := jobs
  obtain ⟨k,slack⟩ := room
  refine (Advice.hasPrefixMenu_iff_samples c).mpr ⟨K,h+k,fun p f shared => ?_⟩
  let g := fun i => (f i).map Prod.fst
  obtain ⟨i,j,ne,agree⟩ := sample (p.map Prod.fst) g (fun i => (shared i).map Prod.fst)
  simp only [g,List.length_map] at agree
  refine ⟨i,j,ne,fun a early => ?_⟩
  have same := agree a (by omega)
  have ia := (shared i).length_le
  have ja := (shared j).length_le
  cases left : S.job ((f i).map Prod.fst) a with
  | none =>
    rw [S.inactive _ _ (by omega) left,S.inactive _ _ (by omega) (same.symm.trans left)]
  | some job =>
    obtain ⟨l,m⟩ := job
    have right := same.symm.trans left
    have fit : l+m ≤ p.length := by
      rcases lt_max_iff.mp early with e|e
      · exact S.fits slack left (by rw [List.length_map];omega)
      · exact S.fits slack right (by rw [List.length_map];omega)
    rw [S.active _ _ left,S.active _ _ right,
      same_piece (shared i) fit,same_piece (shared j) fit]

private theorem hidden {x y : Word σ} {r a : ℕ} (rx : r ≤ x.length) (ry : r ≤ y.length)
    (flags : ∀ j, j < r → (S.tags x)[j]? = (S.tags y)[j]?)
    (early : a < r) (diff : S.job x a ≠ S.job y a) :
    ∃ l m n, S.job x a = some (l,m) ∧ S.job y a = some (l,n) ∧
      m ≠ n ∧ r < l+m ∧ r < l+n := by
  have eq (j) (hj : j < r) := flags j hj
  simp only [tags,List.getElem?_ofFn] at eq
  have atPos (j) (hj : j < r) := eq j hj
  specialize eq a early
  rw [dite_eq_left (early.trans_le rx),dite_eq_left (early.trans_le ry)] at eq
  cases hx : S.job x a with
  | none => cases hy : S.job y a <;> simp_all
  | some left =>
    cases hy : S.job y a with
    | none => simp [hx,hy] at eq
    | some right =>
      obtain ⟨l,m⟩ := left
      obtain ⟨b,n⟩ := right
      obtain ⟨lo,hi,_,same⟩ := S.valid hx
      obtain ⟨lo',hi',_,same'⟩ := S.valid hy
      have both (j) (jl : l ≤ j) (jb : b ≤ j) (jm : j < l+m) (jn : j < b+n) (jr : j < r) :
          (j = l ↔ j = b) ∧ (j+1 = l+m ↔ j+1 = b+n) := by
        simpa [jr.trans_le rx,jr.trans_le ry,same j jl jm,same' j jb jn] using atPos j jr
      have start := (both (max l b) (by omega) (by omega) (by omega) (by omega) (by omega)).1
      obtain rfl : l = b := by omega
      have neq : m ≠ n := by rintro rfl;exact diff (hx.trans hy.symm)
      refine ⟨l,m,n,rfl,rfl,neq,?_⟩
      by_contra! short
      have := (both (min (l+m) (l+n)-1) (by omega) (by omega) (by omega)
        (by omega) (by omega)).2
      omega

/-- Reserve two fresh bit positions for each constraint. A pair of
different ends forbids at most two offsets per previously reserved bit. -/
private theorem paint {I : Type} [Fintype I] {h : ℕ} (room : 4*Fintype.card I < h)
    (P : I → (ℕ → Bool) → Prop)
    (test : ∀ i, (∀ z, P i z) ∨ ∃ e f : ℕ, h ≤ e ∧ h ≤ f ∧ e ≠ f ∧
      ∀ z j, j < h → z (e-1-j) ≠ z (f-1-j) → P i z) :
    ∃ z, ∀ i, P i z := by
  classical
  have assign (s : Finset I) : ∃ (t : Finset ℕ) (bits : ℕ → Bool), t.card ≤ 2*s.card ∧
      ∀ z, (∀ k ∈ t, z k = bits k) → ∀ i ∈ s, P i z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅,fun _ => false,by simp,by simp⟩
    | @insert i s fresh ih =>
      obtain ⟨t,bits,small,ok⟩ := ih
      rw [Finset.card_insert_of_notMem fresh]
      rcases test i with easy|⟨e,f,he,hf,ne,hit⟩
      · exact ⟨t,bits,by omega,fun z same =>
          (Finset.forall_mem_insert ..).mpr ⟨easy z,ok z same⟩⟩
      let used := t.image (fun k => e-1-k) ∪ t.image (fun k => f-1-k)
      have few : used.card < (Finset.range h).card := by
        rw [Finset.card_range]
        apply lt_of_le_of_lt ((Finset.card_union_le ..).trans
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
        have := Finset.card_le_univ s
        omega
      obtain ⟨j,hj,free⟩ := Finset.exists_mem_notMem_of_card_lt_card few
      rw [Finset.mem_range] at hj
      let x := e-1-j
      let y := f-1-j
      have dx : x ∉ t := fun mem => free (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨x,mem,by unfold x;omega⟩))
      have dy : y ∉ t := fun mem => free (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨y,mem,by unfold y;omega⟩))
      have distinct : y ≠ x := by unfold y x;omega
      refine ⟨insert x (insert y t),fun k => if k=x then true else if k=y then false else bits k,
        (Finset.card_insert_le ..).trans (by have := Finset.card_insert_le y t;omega),?_⟩
      intro z same
      rw [Finset.forall_mem_insert]
      refine ⟨hit z j hj ?_,ok z fun k hk => ?_⟩
      · change z x ≠ z y
        rw [same x (by simp),same y (by simp)]
        simp [distinct]
      · have a : k ≠ x := fun eq => dx (eq ▸ hk)
        have b : k ≠ y := fun eq => dy (eq ▸ hk)
        simpa [a,b] using same k (by simp [hk])
  obtain ⟨t,bits,_,ok⟩ := assign Finset.univ
  exact ⟨bits,fun i => ok bits (by simp) i (Finset.mem_univ _)⟩

private def track (z : ℕ → Bool) (w : Word σ) : Word (σ × Bool) :=
  w.mapIdx fun i a => (a,z i)

private theorem probe {w : Word σ} {a l m j : ℕ} (job : S.job w a = some (l,m))
    (pos : j+1 < m) (z : ℕ → Bool) :
    (S.run markedReverse false (track z w))[l+j]? = some (z (l+m-1-j)) := by
  have control : (track z w).map Prod.fst = w := by
    apply List.ext_getElem (by simp [track])
    intro i _ _
    simp [track]
  have here : S.job ((track z w).map Prod.fst) (l+j) = some (l,m) := by
    rw [control];exact (S.valid job).2.2.2 _ (by omega) (by omega)
  rw [S.marked_bit here]
  simp [track,show l+j+1 ≠ l+m by omega,show l+(m-1-j) = l+m-1-j by omega]

variable [Alphabet σ]

theorem jobs_of_menu (m : (S.run markedReverse false).HasPrefixMenu K c) :
    S.JobSamples c := by
  let N := K*K*K
  let I := Fin (N+1)
  let h := 4*Fintype.card (I × I)+1
  refine ⟨N,h,fun p f shared => ?_⟩
  let r := fun i => p.length-c*((f i).length-p.length)
  have le (i j) : r i ≤ (f j).length := (Nat.sub_le ..).trans (shared j).length_le
  obtain ⟨tag,flags⟩ := (S.tags_menu_of_marked m).colors f shared
  let read := fun z i => S.run markedReverse false (track z (f i))
  let P := fun ij : I × I => fun z : ℕ → Bool =>
    tag ij.1 = tag ij.2 → (∀ a, a < r ij.1 → (read z ij.1)[a]? = (read z ij.2)[a]?) →
      ∀ a, a+h < r ij.1 → S.job (f ij.1) a = S.job (f ij.2) a
  have possible : ∃ z, ∀ ij, P ij z := by
    apply paint (h := h) (Nat.lt_succ_self _)
    rintro ⟨i,j⟩
    by_cases same : tag i = tag j
    · by_cases good : ∀ a, a+h < r i → S.job (f i) a = S.job (f j) a
      · exact .inl fun _ _ _ => good
      push Not at good
      obtain ⟨a,early,diff⟩ := good
      have seen (u) (hu : u < r i) := flags i j same u (by unfold r at hu;omega)
      obtain ⟨l,b,d,x,y,ne,far,far'⟩ :=
        S.hidden (le i i) (le i j) seen (a := a) (by omega) diff
      have := (S.valid x).1
      refine .inr ⟨l+b,l+d,by omega,by omega,by omega,fun z k hk sep _ equal => ?_⟩
      have eq := equal (l+k) (show l+k < r i by omega)
      change (S.run markedReverse false (track z (f i)))[l+k]? =
        (S.run markedReverse false (track z (f j)))[l+k]? at eq
      rw [S.probe x (by omega),S.probe y (by omega)] at eq
      exact (sep (Option.some.inj eq)).elim
    · exact .inl fun _ eq => (same eq).elim
  obtain ⟨z,ok⟩ := possible
  have stem (i) : track z p <+: track z (f i) := by
    obtain ⟨s,eq⟩ := shared i
    rw [← eq,track,track,List.mapIdx_append]
    exact List.prefix_append ..
  obtain ⟨color,bits⟩ := m.colors (fun i => track z (f i)) stem
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (tag i,color i))
    (by simp [N])
  have agree (i j) (eq : (tag i,color i) = (tag j,color j)) :=
    ok (i,j) (Prod.mk.inj eq).1 (fun a ha => bits i j (Prod.mk.inj eq).2 a (by
      change a < r i at ha
      simp only [track,List.length_mapIdx]
      unfold r at ha
      omega))
  refine ⟨i,j,ne,fun a early => ?_⟩
  rcases lt_max_iff.mp early with left|right
  · exact agree i j eq a left
  · exact (agree j i eq.symm a right).symm

theorem marked_menu_iff (c : ℕ) :
    (∃ K, (S.run markedReverse false).HasPrefixMenu K c) ↔ S.JobSamples c ∧ S.SlackAt c :=
  ⟨fun ⟨_,m⟩ => ⟨S.jobs_of_menu m,S.slackAt_of_menu m⟩,
    fun ⟨jobs,room⟩ => S.menu_of_jobs jobs room _ _⟩

/-- The data transformation need not even be computable. The same
integer slope works, although the finite menu size may change. -/
theorem all_menus_iff_marked (c : ℕ) :
    (∀ {α Γ : Type} [Finite Γ] (F : Advice α Γ) (b : Γ), ∃ K, (S.run F b).HasPrefixMenu K c) ↔
      ∃ K, (S.run markedReverse false).HasPrefixMenu K c := by
  refine ⟨fun all => all _ _,fun test => ?_⟩
  obtain ⟨jobs,room⟩ := (S.marked_menu_iff c).mp test
  exact fun F => S.menu_of_jobs jobs room F

omit [Alphabet σ] in
/-- With only the flags known, a job crossing the flag cutoff can
lose another `D` times the unknown tail. -/
theorem jobs_of_tags (m : S.tags.HasPrefixMenu K c) (room : S.SlackAt D) :
    S.JobSamples (c+D*(c+1)) := by
  obtain ⟨k,slack⟩ := room
  refine ⟨K,k,fun p f shared => ?_⟩
  obtain ⟨color,flags⟩ := m.colors f shared
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by simp)
  let r := fun i => p.length-c*((f i).length-p.length)
  have le (i j) : r i ≤ (f j).length := (Nat.sub_le ..).trans (shared j).length_le
  have agree (i j) (eq : color i = color j) (a)
      (early : a+k < p.length - (c+D*(c+1))*((f i).length-p.length)) :
      S.job (f i) a = S.job (f j) a := by
    by_contra diff
    rw [Nat.add_mul,Nat.mul_assoc] at early
    have seen (u) (hu : u < r i) := flags i j eq u (by unfold r at hu;omega)
    obtain ⟨l,b,_,x,_,_,far,_⟩ :=
      S.hidden (le i i) (le i j) seen (a := a) (by unfold r;omega) diff
    apply far.not_ge
    apply S.fits slack x
    have bound := Nat.mul_le_mul_left D
      (show (f i).length-r i ≤ (c+1)*((f i).length-p.length) by
        rw [Nat.succ_mul];unfold r;omega)
    unfold r at *
    omega
  refine ⟨i,j,ne,fun a early => ?_⟩
  rcases lt_max_iff.mp early with left|right
  · exact agree i j same a left
  · exact (agree j i same.symm a right).symm

omit [Alphabet σ] in
theorem menu_of_tags [Finite Γ] (m : S.tags.HasPrefixMenu K c) (room : S.SlackAt D)
    (F : Advice α Γ) (b : Γ) : ∃ L, (S.run F b).HasPrefixMenu L (c+D*(c+1)) := by
  refine S.menu_of_jobs (S.jobs_of_tags m room) ?_ F b
  obtain ⟨k,slack⟩ := room
  have le : D ≤ c+D*(c+1) := by rw [Nat.mul_succ];omega
  exact ⟨k,fun w i l n hit => (slack w i l n hit).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ le) le_rfl)⟩

omit [Alphabet σ] in
theorem marked_menu_iff_of_variation (v : S.tags.finite_future_variation) (c : ℕ) :
    (∃ K, (S.run markedReverse false).HasPrefixMenu K c) ↔ S.SlackAt c := by
  obtain ⟨_,m⟩ := Advice.hasPrefixMenu_zero_iff.mpr v
  refine ⟨fun ⟨_,h⟩ => S.slackAt_of_menu h,fun room => ?_⟩
  simpa using S.menu_of_tags m room markedReverse false

theorem marked_closed_menu_iff :
    (Nonempty (S.run markedReverse false).rt_closed ∧
      ∃ K c, (S.run markedReverse false).HasPrefixMenu K c) ↔
    (Nonempty S.tags.rt_closed ∧ ∃ K c, S.tags.HasPrefixMenu K c) ∧ S.Slack := by
  constructor
  · rintro ⟨⟨cl⟩,_,c,m⟩
    exact ⟨⟨S.tags_closed_of_marked cl,_,c,S.tags_menu_of_marked m⟩,c,S.slackAt_of_menu m⟩
  rintro ⟨⟨⟨cl⟩,_,_,m⟩,D,room⟩
  obtain ⟨_,test⟩ := S.menu_of_tags m room markedReverse false
  exact ⟨S.closed cl ⟨D,room⟩ markedReverse_rt.toLtAdvice false,_,_,test⟩

/-- No effectiveness hypothesis on the schedule. The prefix-menu
converse for this test reduces exactly to the same question for flags
when there is slack; otherwise both sides of the test are false. -/
theorem marked_converse_iff :
    ((S.run markedReverse false).IsChunked ↔ Nonempty (S.run markedReverse false).rt_closed ∧
      ∃ K c, (S.run markedReverse false).HasPrefixMenu K c) ↔
    (S.Slack → (S.tags.IsChunked ↔ Nonempty S.tags.rt_closed ∧ ∃ K c, S.tags.HasPrefixMenu K c)) := by
  rw [S.marked_chunked_iff,S.marked_closed_menu_iff]
  by_cases room : S.Slack <;> simp [room]

theorem chunked_iff_closed_and_menu (witnesses : S.tags.HasFiniteWitnesses) :
    (S.run markedReverse false).IsChunked ↔ Nonempty (S.run markedReverse false).rt_closed ∧
      ∃ K c, (S.run markedReverse false).HasPrefixMenu K c :=
  S.marked_converse_iff.mpr fun _ => witnesses.chunked_iff_closed_and_menu

end CellularAutomata.Intervals.Schedule
