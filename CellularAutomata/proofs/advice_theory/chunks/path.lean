import CellularAutomata.proofs.advice_theory.chunks.converse
import CellularAutomata.proofs.advice_theory.chunks.edits

/-!
# Linear suffix requests on an input path

Use the longest prefix of each answer that already occurred on this path.
At a cut, two requests still needing new letters cannot use the same whole
menu entry: the earlier answer would witness reuse for the later one.
Counting cuts gives a linear budget without constructing linked menus.
This does not compute the requests in real time.
-/

namespace CellularAutomata.Advice.Suffixes

variable {α β : Type} (y : ℕ → Word β)

def Saved (n l : ℕ) :=
  l ≤ n ∧ (l = 0 ∨ ∃ i < n, (y n).take l <+: y i)

noncomputable def reuse (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n+1)).filter (Saved y n)).sup id

theorem reuse_spec (n : ℕ) : Saved y n (reuse y n) := by
  classical
  let S := (Finset.range (n+1)).filter (Saved y n)
  have ne : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by simp, Nat.zero_le _,.inl rfl⟩⟩
  obtain ⟨k,hk,eq⟩ := Finset.exists_mem_eq_sup S ne id
  change Saved _ n (S.sup id)
  rw [eq]
  exact (Finset.mem_filter.mp hk).2

noncomputable def cost (n : ℕ) := n - reuse y n

theorem reconstruct (lengths : ∀ i, (y i).length = i) (n : ℕ) :
    cost y n ≤ n ∧ (cost y n = n ∨ ∃ i < n,
      (y i).take (n-cost y n) ++ (y n).drop (n-cost y n) = y n) := by
  obtain ⟨le,seen⟩ := reuse_spec y n
  unfold cost
  refine ⟨Nat.sub_le ..,?_⟩
  rw [Nat.sub_sub_self le]
  rcases seen with e|⟨i,lt,pre⟩
  · exact .inl (by rw [e,Nat.sub_zero])
  have eq := List.prefix_iff_eq_take.mp pre
  rw [List.length_take,lengths,min_eq_left le] at eq
  exact .inr ⟨i,lt,by rw [← eq,List.take_append_drop]⟩

def Live (c p n : ℕ) := p ≤ n ∧ (c+1)*(n-p) < cost y n

variable {A : Advice α β} {K c : ℕ} {w : ℕ → Word α}

theorem width (h : A.HasPrefixMenu K c) (lengths : ∀ i, (w i).length = i)
    (path : ∀ i j, i ≤ j → w i <+: w j)
    (p : ℕ) (jobs : Finset ℕ) (live : ∀ n ∈ jobs, Live (A.f ∘ w) c p n) :
    jobs.card ≤ K := by
  classical
  obtain ⟨M,size,hit⟩ := h (w p)
  choose u mem pre len using hit
  let f := fun n => u ((w n).drop p)
  have spec (n) (hn : n ∈ jobs) :
      f n <+: A (w n) ∧ reuse (A.f ∘ w) n < (f n).length := by
    obtain ⟨pn,gap⟩ := live n hn
    rw [cost,Nat.add_mul,one_mul] at gap
    have bound := len ((w n).drop p)
    rw [List.length_drop,lengths,lengths] at bound
    refine ⟨?_,lt_of_lt_of_le (by omega) bound⟩
    have eq := List.prefix_iff_eq_take.mp (path p n pn)
    rw [lengths] at eq
    have append : w p ++ (w n).drop p = w n := by rw [eq,List.take_append_drop]
    simpa only [append] using pre ((w n).drop p)
  have distinct (i n) (hi : i ∈ jobs) (hn : n ∈ jobs) (lt : i < n) (eq : f i = f n) :
      False := by
    have old := (spec i hi).1
    rw [eq] at old
    have cap := old.length_le
    rw [advice_len,lengths] at cap
    have seen : Saved (A.f ∘ w) n (f n).length :=
      ⟨by omega,.inr ⟨i,lt,by simp only [Function.comp_apply]; rwa [← List.prefix_iff_eq_take.mp
        (spec n hn).1]⟩⟩
    have le : (f n).length ≤ reuse (A.f ∘ w) n :=
      Finset.le_sup (f := id) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),seen⟩)
    exact (spec n hn).2.not_ge le
  refine le_trans (Finset.card_le_card_of_injOn f (fun _ _ => mem _) ?_) size
  intro i hi n hn eq
  exact le_antisymm (le_of_not_gt fun lt => distinct _ _ hn hi lt eq.symm)
    (le_of_not_gt fun lt => distinct _ _ hi hn lt eq)

theorem total_of_width (charge : ℕ → ℕ) (le : ∀ n, charge n ≤ n)
    (bound : ∀ p (jobs : Finset ℕ),
      (∀ n ∈ jobs, p ≤ n ∧ (c+1)*(n-p) < charge n) → jobs.card ≤ K)
    (N : ℕ) : ∑ n ∈ Finset.range (N+1), charge n ≤ (c+1)*(N*K) := by
  classical
  let live := fun p n => p ≤ n ∧ (c+1)*(n-p) < charge n
  let P := Finset.Ioc 0 N
  have pay (n) (hn : n ∈ Finset.range (N+1)) :
      charge n ≤ (c+1)*∑ p ∈ P, if live p n then 1 else 0 := by
    let d := charge n
    let k := (d+c)/(c+1)
    have dn : d ≤ n := le n
    have kn : k ≤ n := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < c+1)).mpr
      rw [Nat.succ_mul,Nat.mul_add,Nat.mul_one]; omega
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    have sub : Finset.Ioc (n-k) n ⊆ P.filter (fun p => live p n) := by
      intro p hp
      obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hp
      have key := Nat.mul_le_mul_left (c+1) (show n-p+1 ≤ k by omega)
      have rem : (c+1)*k ≤ d+c := Nat.mul_div_le ..
      rw [Nat.mul_add,Nat.mul_one] at key
      have nw := Finset.mem_range.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,hi,by omega⟩
    have count := Finset.card_le_card sub
    rw [Nat.card_Ioc,Nat.sub_sub_self kn] at count
    refine le_trans ?_ (Nat.mul_le_mul_left (c+1) count)
    have key := Nat.mod_lt (d+c) (by omega : 0 < c+1)
    have eq := Nat.mod_add_div (d+c) (c+1)
    change d ≤ (c+1)*((d+c)/(c+1))
    omega
  refine (Finset.sum_le_sum pay).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply Nat.mul_le_mul_left
  have step (p) (_ : p ∈ P) :
      (∑ n ∈ Finset.range (N+1), if live p n then 1 else 0) ≤ K := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact bound p _ fun _ hn => (Finset.mem_filter.mp hn).2
  simpa [P] using Finset.sum_le_sum step

theorem total (bound : ∀ p (jobs : Finset ℕ), (∀ n ∈ jobs, Live y c p n) → jobs.card ≤ K)
    (N : ℕ) : ∑ n ∈ Finset.range (N+1), cost y n ≤ (c+1)*(N*K) :=
  total_of_width (cost y) (fun _ => Nat.sub_le ..) bound N

/-- Each distinct nonempty output prefix is written once. Proper ancestors
are strictly earlier, even within a tick. This does not bound the number
of old vertices that must remain accessible. -/
def Schedule (K c : ℕ) (time : Word β → ℕ) : Prop :=
  (∀ n, time (y n) = (c+1)*n) ∧
  (∀ n x z, x <+: z → z <+: y n → x.length < z.length → time x < time z) ∧
  ∀ t (nodes : Finset (Word β)),
    (∀ x ∈ nodes, x ≠ [] ∧ (∃ n, x <+: y n) ∧ time x = t) → nodes.card ≤ K

theorem schedule (lengths : ∀ n, (y n).length = n)
    (bound : ∀ p (jobs : Finset ℕ), (∀ n ∈ jobs, Live y c p n) → jobs.card ≤ K) :
    ∃ time, Schedule y K c time := by
  classical
  let first (x : Word β) := if h : ∃ n, x <+: y n then Nat.find h else 0
  have owner {x : Word β} (h : ∃ n, x <+: y n) : x <+: y (first x) := by
    simp only [first,dite_eq_left h]
    exact Nat.find_spec h
  have early {x : Word β} {n} (h : x <+: y n) : first x ≤ n := by
    simp only [first,dite_eq_left (show ∃ i, x <+: y i from ⟨n,h⟩)]
    exact Nat.find_min' _ h
  have fits {x : Word β} (h : ∃ n, x <+: y n) : x.length ≤ first x := by
    simpa only [lengths] using (owner h).length_le
  let time := fun x : Word β => c * first x + x.length
  refine ⟨time,fun n => ?_,fun n x z xz zn lt => ?_,fun t nodes spec => ?_⟩
  · have e : first (y n) = n := le_antisymm (early List.prefix_rfl)
      (by simpa only [lengths] using fits (x := y n) ⟨n,List.prefix_rfl⟩)
    simp [time,e,lengths,Nat.succ_mul]
  · exact Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_left c (early (xz.trans (owner ⟨n,zn⟩)))) lt
  let p := (t+c)/(c+1)
  have live (x) (hx : x ∈ nodes) : Live y c p (first x) := by
    obtain ⟨ne,seen,eq⟩ := spec x hx
    have fresh : reuse y (first x) < x.length := by
      by_contra! le
      obtain ⟨_,zero|⟨i,lt,old⟩⟩ := reuse_spec y (first x)
      · exact ne (List.length_eq_zero_iff.mp (by omega))
      have pre : x <+: (y (first x)).take (reuse y (first x)) := by
        rw [List.prefix_iff_eq_take,List.take_take,min_eq_left le]
        exact List.prefix_iff_eq_take.mp (owner seen)
      exact lt.not_ge (early (pre.trans old))
    change c * first x + x.length = t at eq
    have cap := fits seen
    have pn : p ≤ first x := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < c+1)).mpr
      rw [Nat.succ_mul,Nat.mul_comm (first x),Nat.succ_mul]; omega
    have hi := Nat.mod_lt (t+c) (by omega : 0 < c+1)
    have lo : (t+c) % (c+1) + (c+1)*p = t+c := Nat.mod_add_div ..
    refine ⟨pn,?_⟩
    rw [Nat.mul_sub,Nat.succ_mul c (first x),cost]
    omega
  have inj : Set.InjOn first nodes := by
    intro x hx z hz e
    obtain ⟨_,sx,tx⟩ := spec x hx
    obtain ⟨_,sz,tz⟩ := spec z hz
    have pre := owner sx
    rw [e] at pre
    have len : x.length = z.length := by
      unfold time at tx tz
      rw [e] at tx
      omega
    exact (List.prefix_iff_eq_take.mp pre).trans (by rw [len,← List.prefix_iff_eq_take.mp (owner sz)])
  rw [← Finset.card_image_of_injOn inj]
  apply bound p
  intro n hn
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
  exact live x hx

end CellularAutomata.Advice.Suffixes

namespace CellularAutomata.Advice

open Suffixes

theorem IsUniformlyLocallySimulatable.unary_suffixes {β : Type} [Alphabet β]
    {A : Advice Unit β} (h : A.IsUniformlyLocallySimulatable) :
    let y := fun n => A (List.replicate n ())
    ∃ (K c : ℕ) (d : ℕ → ℕ),
      (∀ n, d n ≤ n ∧ (d n = n ∨ ∃ i < n,
        (y i).take (n-d n) ++ (y n).drop (n-d n) = y n)) ∧
      (∀ N, ∑ n ∈ Finset.range (N+1), d n ≤ (c+1)*(N*K)) ∧
      (∀ p (jobs : Finset ℕ), (∀ n ∈ jobs, p ≤ n ∧ (c+1)*(n-p) < d n) → jobs.card ≤ K) ∧
      ∃ time, Schedule y K c time := by
  intro y
  obtain ⟨K,c,m⟩ := h.closed_and_menu.2
  have bound := width (w := fun n => List.replicate n ()) m (by simp)
    (fun i j le => List.prefix_replicate_iff.mpr ⟨by simpa using le,by simp⟩)
  exact ⟨K,c,cost y,reconstruct y (by simp [y]),total y bound,bound,
    schedule y (by simp [y]) bound⟩

end CellularAutomata.Advice

namespace CellularAutomata.Advice.Suffixes

open MenuTests

variable {β : Type} [Alphabet β] {A : Advice Unit β}

private def emit (x : Bool × β) : Word β := if x.1 then [x.2] else []

omit [Alphabet β] in
private theorem payload (u : Word β) (i j : ℕ) (le : i ≤ j) (fit : j ≤ u.length) :
    (((List.replicate i true ++ List.replicate (u.length-i) false).zip u).take j).flatMap
      emit = u.take i := by
  have left (v : Word β) :
      ((List.replicate v.length true).zip v).flatMap emit = v := by
    induction v <;> simp [List.replicate_succ,emit, *]
  have right (v : Word β) (k : ℕ) :
      (((List.replicate v.length false).zip v).take k).flatMap emit = [] := by
    induction v generalizing k with
    | nil => simp
    | cons a v ih => cases k <;> simp [List.replicate_succ,emit,ih]
  have len : (u.take i).length = i := List.length_take_of_le (by omega)
  have split : (List.replicate i true ++ List.replicate (u.length-i) false).zip u =
      (List.replicate (u.take i).length true).zip (u.take i) ++
      (List.replicate (u.drop i).length false).zip (u.drop i) := by
    rw [← List.zip_append (by simp),List.take_append_drop,len,List.length_drop]
  rw [split,List.take_append,List.take_of_length_le (by simp [len,le]),List.flatMap_append,left,right,
    List.append_nil]

/-- A marked depth is reusable iff it is at most `reuse`. Test this at
the original deadline, using the first false flag one tick after the
last selected letter so that the earlier answer can end exactly there. -/
theorem reuse_test (cl : A.rt_closed) :
    ∃ P : Word Bool → Prop, Test P ∧ ∀ n i, 0 < i → i ≤ n →
      (P (List.replicate i true ++ List.replicate (n-i) false) ↔
        i ≤ reuse (fun k => A (List.replicate k ())) n) := by
  classical
  let y := fun k => A (List.replicate k ())
  have len (k) : (y k).length = k := by simp [y]
  have earlier := MenuLinks.output_test cl (fun _ : Bool × β => ()) emit []
  obtain ⟨C,ok⟩ := ((Test.marked (fun x : Bool × β => !x.1)).conj
    (Chunks.prior earlier)).somePrefix
  let π := fun _ : Bool => ()
  let D := (cl Bool π).map C
  refine ⟨(· ∈ D.L),⟨D,fun _ => Iff.rfl⟩,fun n i pos le => ?_⟩
  let flags := List.replicate i true ++ List.replicate (n-i) false
  let z := flags.zip (y n)
  have fl : flags.length = n := by simp [flags,Nat.add_sub_of_le le]
  have zl : z.length = n := by simp [z,fl,len]
  have input : (A.lift π).annotate flags = z := by
    simp [annotate,lift,π,List.map_const',fl,z,y]
  change flags ∈ D.L ↔ i ≤ reuse y n
  unfold D
  rw [(cl Bool π).spec]
  change (A.lift π).annotate flags ∈ C.L ↔ _
  rw [input,ok]
  have mark (j) (hj : j ≤ n) :
      (∃ x ∈ z.take j, (!x.1) = true) ↔ i < j := by
    have eq : (z.take j).map Prod.fst = flags.take j := by
      rw [List.map_take,List.map_fst_zip (by rw [fl,len])]
    have iff : (∃ x ∈ z.take j, (!x.1) = true) ↔ false ∈ (z.take j).map Prod.fst := by
      rw [List.mem_map]
      simp
    rw [iff,eq]
    by_cases h : i < j
    · simp [flags,List.take_append,h,show n-i ≠ 0 by omega,show j-i ≠ 0 by omega]
    · unfold flags
      rw [List.take_append_of_le_length (by simp; omega)]
      simp [h]
  have matchAt (j) (lo : i < j) (hi : j ≤ n) :
      ((z.take j).dropLast.flatMap emit ++ [] <+:
        A ((z.take j).dropLast.map (fun _ => ()))) ↔ (y n).take i <+: y (j-1) := by
    have eq : (z.take j).dropLast = z.take (j-1) := by
      rw [List.dropLast_eq_take,List.length_take,zl,min_eq_left hi,List.take_take,
        min_eq_left (by omega)]
    have pay := payload (y n) i (j-1) (by omega) (by rw [len]; omega)
    rw [len] at pay
    rw [eq,pay,List.append_nil,List.map_const',List.length_take,zl,min_eq_left (by omega)]
  constructor
  · rintro ⟨v,pre,_,m,a⟩
    have hi := pre.length_le.trans_eq zl
    rw [List.prefix_iff_eq_take.mp pre] at m a
    have lo := (mark _ hi).mp m
    have saved : Saved y n i := ⟨le,.inr ⟨v.length-1,by omega,(matchAt _ lo hi).mp a⟩⟩
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),saved⟩)
  intro used
  obtain ⟨_,zero|⟨k,lt,pre⟩⟩ := reuse_spec y n
  · omega
  have sub : (y n).take i <+: y k := by
    refine List.IsPrefix.trans ?_ pre
    rw [List.prefix_iff_eq_take,List.length_take,len,min_eq_left le,List.take_take,min_eq_left used]
  have cap := sub.length_le
  rw [List.length_take,len,len,min_eq_left le] at cap
  exact ⟨z.take (k+1),List.take_prefix ..,by
    intro e
    have bad := congrArg List.length e
    simp [zl] at bad
    omega,
    (mark _ lt).mpr (by omega),(matchAt _ (by omega) lt).mpr sub⟩

end CellularAutomata.Advice.Suffixes
