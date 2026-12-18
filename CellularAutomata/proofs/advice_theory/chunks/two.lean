import CellularAutomata.proofs.advice_theory.chunks.binary_menu
import CellularAutomata.proofs.advice_theory.chunks.visits
import CellularAutomata.proofs.advice_theory.chunks.witnesses

/-!
# Splitting two exact histories

Compare the answer on a prefix with the one obtained by adding a letter.
Mark their first difference, if it is inside the old prefix. With at most
two histories, every such mark at `i` forces the two possible histories
at length `i+1` to agree through length `i`. Thus the marks are reset
points for a backward parity scan.

The scan tells, at every prefix, whether the final answer disagrees with
stopping there. On input annotated with these bits there is just one live
history. Both subproblems are strongly RT-closed if the original advice is.
The split is exact for each advice, not just for the universal conjecture:
the disagreement bits themselves have precisely the original jumps.
-/

namespace CellularAutomata.Advice

open MenuTests Fractional

namespace TwoHistories

variable {α β : Type} {A : Advice α β} {p x y z : Word α} {i : ℕ}

private theorem three (m : A.HasPrefixMenu 2 0) (px : p <+: x) (py : p <+: y) (pz : p <+: z) :
    (A x).take p.length = (A y).take p.length ∨
    (A x).take p.length = (A z).take p.length ∨
    (A y).take p.length = (A z).take p.length := by
  classical
  obtain ⟨s,size,hit⟩ := m p
  let t := s.image (List.take p.length)
  have mem {v} (pre : p <+: v) : (A v).take p.length ∈ t := by
    obtain ⟨u,rfl⟩ := pre
    obtain ⟨w,hw,⟨r,eq⟩,len⟩ := hit u
    rw [← eq,List.take_append_of_le_length (by simpa using len)]
    exact Finset.mem_image_of_mem _ hw
  by_cases xy : (A x).take p.length = (A y).take p.length
  · exact .inl xy
  by_cases xz : (A x).take p.length = (A z).take p.length
  · exact .inr (.inl xz)
  have bound : (t.erase ((A x).take p.length)).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (mem px)]
    have : t.card ≤ 2 := Finset.card_image_le.trans size
    omega
  exact .inr (.inr (Finset.card_le_one_iff.mp bound
    (Finset.mem_erase.mpr ⟨Ne.symm xy,mem py⟩) (Finset.mem_erase.mpr ⟨Ne.symm xz,mem pz⟩)))

private theorem shorter {u v : Word β} {k : ℕ} (le : i ≤ k) (eq : u.take k = v.take k) :
    u.take i = v.take i := by
  simpa only [List.take_take,min_eq_left le] using congrArg (List.take i) eq

private def Split (A : Advice α β) (i : ℕ) (x y : Word α) :=
  (A x).take i = (A y).take i ∧ (A x).take (i+1) ≠ (A y).take (i+1)

private theorem locked (m : A.HasPrefixMenu 2 0) (len : p.length = i+1)
    (px : p <+: x) (py : p <+: y) (diff : Split A i x y)
    {u v} (pu : p <+: u) (pv : p <+: v) : (A u).take i = (A v).take i := by
  have same {z} (pz : p <+: z) : (A x).take i = (A z).take i := by
    have h := three m px py pz
    rw [len] at h
    rcases h.resolve_left diff.2 with eq|eq
    · exact shorter (Nat.le_succ _) eq
    exact diff.1.trans (shorter (Nat.le_succ _) eq)
  exact (same pu).symm.trans (same pv)

private def Changed (A : Advice α β) (w : Word α) (i : ℕ) :=
  ∃ x, x <+: w ∧ i < x.length ∧ ∃ a, Split A i x (x ++ [a])

private theorem adjacent {w : Word α} (pre : p <+: w) (ne : (A p).take i ≠ (A w).take i) :
    ∃ x, p <+: x ∧ x <+: w ∧ ∃ a, (A x).take i ≠ (A (x ++ [a])).take i := by
  obtain ⟨s,rfl⟩ := pre
  induction s using List.reverseRecOn with
  | nil => simp at ne
  | append_singleton s a ih =>
    rw [← List.append_assoc] at ne ⊢
    by_cases e : (A p).take i = (A (p ++ s)).take i
    · exact ⟨_,List.prefix_append ..,List.prefix_append ..,a,e ▸ ne⟩
    obtain ⟨x,px,sub,h⟩ := ih e
    exact ⟨_,px,sub.trans (List.prefix_append ..),h⟩

private theorem extends_take {w : Word α} (sub : x <+: w) (hi : i < x.length) :
    w.take (i+1) <+: x :=
  List.prefix_of_prefix_length_le (List.take_prefix ..) sub ((List.length_take_le ..).trans hi)

private theorem carry (m : A.HasPrefixMenu 2 0) {w : Word α} (hi : i < w.length) :
    (A (w.take (i+1))).take i ≠ (A w).take i ↔
      ¬Changed A w i ∧ A (w.take (i+1)) ≠ (A w).take (i+1) := by
  let p := w.take (i+1)
  have len : p.length = i+1 := by simp [p,hi]
  have pre : p <+: w := List.take_prefix ..
  have full : (A p).take (i+1) = A p := List.take_of_length_le (by simp [len])
  constructor
  · intro ne
    refine ⟨?_,fun e => ne (shorter (Nat.le_succ i) (full.trans e))⟩
    rintro ⟨x,sub,lt,a,diff⟩
    have px := extends_take sub lt
    exact ne (locked m len px (px.trans (List.prefix_append ..)) diff List.prefix_rfl pre)
  rintro ⟨no,ne⟩ eq
  have diff : Split A i p w := ⟨eq,by rwa [full]⟩
  obtain ⟨x,px,sub,a,step⟩ := adjacent pre diff.2
  exact no ⟨x,sub,show i+1 ≤ x.length by rw [← len];exact px.length_le,a,
    locked m len List.prefix_rfl pre diff px (px.trans (List.prefix_append ..)),step⟩

open Classical in
private noncomputable def flags (P : Word α → Prop) := prefix_mem {v | P v}

private theorem flags_at (P : Word α → Prop) (w : Word α) (hi : i < w.length) :
    (flags P w)[i]'(by simpa using hi) = true ↔ P (w.take (i+1)) := by
  simp [flags,prefix_mem]
  rfl

private theorem flags_two [Alphabet α] {P : Word α → Prop} (rt : Test P) :
    Nonempty (flags P).IsTwoStageAdvice := by
  obtain ⟨C,test⟩ := rt
  have eq : flags P = prefix_mem C.L := by
    apply advice_eq_iff
    funext w
    apply List.ext_getElem (by simp)
    intro j hj _
    apply Bool.eq_iff_iff.mpr
    rw [flags_at P w (by simpa using hj)]
    simp [prefix_mem,test]
  rw [eq]
  exact ⟨advice_prefix_mem_is_two_stage_advice C⟩

private def different (v : Word (β × β)) := v.map Prod.fst ≠ v.map Prod.snd

/-- First disagreement on trying `a` after the current prefix. -/
noncomputable def jump (A : Advice α β) (a : α) : Advice α Bool :=
  (A.zip (A.fixedFuture [a])).compose
    (flags fun v => ¬different v.dropLast ∧ different v)

private theorem jump_at (A : Advice α β) (a : α) (w : Word α) (hi : i < w.length) :
    (jump A a w)[i]? = some true ↔ Split A i w (w ++ [a]) := by
  let v := (A.zip (A.fixedFuture [a])) w
  have le : i < v.length := by simpa [v] using hi
  rw [← List.getElem_eq_iff (by simpa using hi)]
  change (flags _ v)[i]'(by simp [v,hi]) = true ↔ _
  rw [flags_at _ _ le,List.dropLast_take le,Nat.succ_sub_one]
  have left : v.map Prod.fst = A w := List.map_fst_zip (by simp)
  have right : v.map Prod.snd = (A.fixedFuture [a]) w := List.map_snd_zip (by simp)
  simp only [different,List.map_take,left,right,fixedFuture,rel_repr,List.take_take,
    min_eq_left (show i+1 ≤ w.length from hi),min_eq_left hi.le,not_not,Split]

theorem oneSite (m : A.HasPrefixMenu 2 0) (a : α) : (jump A a).OneSite := by
  have order {p x y : Word α} {i j : ℕ} (px : p <+: x) (py : p <+: y)
      (hj : j < p.length) (left : Split A i x (x ++ [a])) (right : Split A j y (y ++ [a])) :
      j ≤ i := by
    by_contra! lt
    have qx := extends_take List.prefix_rfl hj |>.trans px
    have qy := extends_take List.prefix_rfl hj |>.trans py
    exact left.2 (shorter lt (locked m (by simp [hj]) qy
      (qy.trans (List.prefix_append ..)) right qx (qx.trans (List.prefix_append ..))))
  intro p x y px py i j hi hj left right
  have l := (jump_at A a x (hi.trans_le px.length_le)).mp left
  have r := (jump_at A a y (hj.trans_le py.length_le)).mp right
  exact le_antisymm (order py px hi r l) (order px py hj l r)

private theorem first_two [Alphabet β] :
    Nonempty (flags fun v : Word (β × β) => ¬different v.dropLast ∧ different v).IsTwoStageAdvice := by
  have d : Test (different (β := β)) := by
    have same := Test.equal (fun x : β × β => [x.1]) (fun x => [x.2])
    exact same.neg.congr fun _ => by rw [← List.map_eq_flatMap,← List.map_eq_flatMap];rfl
  exact flags_two ((Chunks.prior d).neg.conj d)

theorem jump_closed [Alphabet α] [Alphabet β] (cl : A.rt_closed) (a : α) :
    Nonempty (jump A a).rt_closed := by
  exact ⟨rt_closed_compose_rt_closed _ _ (rt_closed_zip _ _ cl (fixedFuture_rt_closed cl [a]))
    first_two.some.rt_closed⟩

theorem jump_chunked [Alphabet α] [Alphabet β] (h : A.IsChunked) (a : α) :
    (jump A a).IsChunked :=
  restartable_iff_chunked.mp (((restartable_iff_chunked.mpr h).zip
    (restartable_iff_chunked.mpr (h.fixedFuture [a]))).comp (.twoStage first_two.some))

/-- At every nonempty prefix, compare its stopping answer with the
corresponding part of the final answer. -/
noncomputable def signs (A : Advice α β) :=
  A.retainInput.compose (flags fun v => v ∉ A.graph_language)

private theorem signs_at (A : Advice α β) (w : Word α) (hi : i < w.length) :
    (signs A w)[i]'(by simpa using hi) = true ↔ A (w.take (i+1)) ≠ (A w).take (i+1) := by
  change (flags _ (A.retainInput w))[i]'(by simp [hi]) = true ↔ _
  rw [flags_at _ _ (by simpa using hi)]
  change (A.retainInput w |>.take (i+1)).map Prod.snd ≠
    A ((A.retainInput w |>.take (i+1)).map Prod.fst) ↔ _
  rw [List.map_take,List.map_take,retainInput_snd,retainInput_fst,ne_comm]

private noncomputable def flips (A : Advice α β) :=
  flags fun v => A v.dropLast ≠ (A v).dropLast

private theorem flips_two [Alphabet α] [Alphabet β] (cl : A.rt_closed) :
    Nonempty (flips A).IsTwoStageAdvice := by
  have test : Test fun v => v ∈ A.graph_language := Test.iff_rt.mpr (A.graph_language_in_ca_rt cl)
  refine flags_two (((Chunks.prior test).neg.read (A.rt_closed_retainInput cl)).congr fun w => ?_)
  change (A.retainInput w).dropLast.map Prod.snd ≠ A ((A.retainInput w).dropLast.map Prod.fst) ↔ _
  rw [List.map_dropLast,List.map_dropLast,retainInput_snd,retainInput_fst,ne_comm]

private noncomputable def stops (A : Advice Bool β) :=
  ((jump A false).visits.zip (jump A true).visits).map fun x => x.1 || x.2

private theorem stops_at {B : Advice Bool β} (m : B.HasPrefixMenu 2 0)
    (w : Word Bool) (hi : i < w.length) :
    (stops B w)[i]'(by simpa using hi) = true ↔ Changed B w i := by
  have atLetter (a) : ((jump B a).visits w)[i]'(by simpa using hi) = true ↔
      ∃ x, x <+: w ∧ i < x.length ∧ Split B i x (x ++ [a]) := by
    rw [(oneSite m a).visits_iff hi]
    refine exists_congr fun x => and_congr_right fun _ => ⟨fun mark => ?_,?_⟩
    · have lt : i < x.length := by simpa using (List.getElem?_eq_some_iff.mp mark).choose
      exact ⟨lt,(jump_at B a x lt).mp mark⟩
    exact fun ⟨lt,diff⟩ => (jump_at B a x lt).mpr diff
  simp only [stops,map_apply,zip_apply,List.getElem_map,List.getElem_zip,Bool.or_eq_true,
    atLetter,Changed,Bool.exists_bool,exists_or,and_or_left]

private def backward : FiniteStateTransducer (Bool × Bool) Bool where
  Q := Bool × Bool
  q0 := (false,false)
  δ q x := (x.1 ^^ (!x.2 && q.1),q.1)
  f := Prod.snd

variable [Alphabet β]

private def disagrees (A : Advice α β) (w : Word α) (k : ℕ) :=
  decide (A (w.take k) ≠ (A w).take k)

private theorem parity (m : A.HasPrefixMenu 2 0) (w : Word α) (hi : i < w.length) :
    (decide (A (w.take i) ≠ (A (w.take (i+1))).take i) ^^
      decide ((A (w.take (i+1))).take i ≠ (A w).take i)) = disagrees A w i := by
  have pre := List.take_prefix i w
  have step : w.take i <+: w.take (i+1) := List.prefix_take_iff.mpr
    ⟨pre,(List.length_take_le ..).trans (Nat.le_succ _)⟩
  have eq := three m (List.prefix_rfl (l := w.take i)) step pre
  have full : (A (w.take i)).length ≤ i := by simp
  simp only [List.length_take,min_eq_left hi.le,List.take_of_length_le full] at eq
  rcases eq with e|e|e
  · simp [disagrees,e]
  · simp [disagrees,e,ne_comm]
  simp [disagrees,e]

private theorem scan_step {B : Advice Bool β} (m : B.HasPrefixMenu 2 0)
    (w : Word Bool) (hi : i < w.length) :
    ((flips B w)[i]'(by simpa using hi) ^^
      (!(stops B w)[i]'(by simpa using hi) && disagrees B w (i+1))) = disagrees B w i := by
  have event : (flips B w)[i]'(by simpa using hi) =
      decide (B (w.take i) ≠ (B (w.take (i+1))).take i) := by
    apply Bool.eq_iff_iff.mpr
    rw [flips,flags_at _ _ hi,List.dropLast_take hi,List.dropLast_eq_take]
    simp [hi]
  have next : (!(stops B w)[i]'(by simpa using hi) && disagrees B w (i+1)) =
      decide ((B (w.take (i+1))).take i ≠ (B w).take i) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,stops_at m w hi,
      disagrees,decide_eq_true_eq,decide_eq_true_eq,carry m hi]
  rw [event,next,parity m w hi]

open FiniteStateTransducer in
private theorem reconstruct {B : Advice Bool β} (m : B.HasPrefixMenu 2 0) :
    ((flips B).zip (stops B)).compose backward.advice = signs B := by
  apply advice_eq_iff
  funext w
  let v := ((flips B).zip (stops B)) w
  have len : v.length = w.length := advice_len ..
  have state (j : ℕ) (hj : j ≤ v.length) :
      (backward.scanr_reduce (v.drop j)).1 = disagrees B w j := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [List.drop_length,scanr_reduce_empty,len]
      simp [disagrees,backward,List.take_of_length_le (show (B w).length ≤ w.length by simp)]
    | of_succ j hj ih =>
      rw [List.drop_eq_getElem_cons hj,scanr_reduce_cons]
      change (v[j].1 ^^ (!v[j].2 && (backward.scanr_reduce (v.drop (j+1))).1)) = _
      rw [ih]
      simp only [v,zip_apply,List.getElem_zip]
      exact scan_step m w (hj.trans_eq len)
  change backward.scanr v = _
  apply List.ext_getElem (by simp [len])
  intro j hj _
  have lt : j < v.length := by simpa using hj
  have entry := scanr_get'_eq1 (M := backward) v ⟨j,lt⟩
  simp only [Fin.getElem_fin] at entry
  rw [entry]
  change (backward.scanr_reduce (v.drop (j+1))).1 = _
  rw [state _ lt]
  exact Bool.eq_iff_iff.mpr (by rw [signs_at _ _ (lt.trans_eq len),disagrees,decide_eq_true_eq])

theorem signs_of_jumps {B : Advice Bool β} (cl : B.rt_closed) (m : B.HasPrefixMenu 2 0)
    (read : ∀ a, (jump B a).IsChunked) : (signs B).IsChunked := by
  have coded (a) := restartable_iff_chunked.mpr (read a).visits
  have resets : WithRestarts (stops B) := ((coded false).zip (coded true)).map _
  rw [← reconstruct m]
  exact restartable_iff_chunked.mp (((WithRestarts.twoStage (flips_two cl).some).zip resets).comp
    (.twoStage (scanAsTwoStage backward)))

omit [Alphabet β] in
private theorem unique (m : A.HasPrefixMenu 2 0) (px : p <+: x) (py : p <+: y)
    (agree : (signs A x).take p.length = (signs A y).take p.length) :
    (A x).take p.length = (A y).take p.length := by
  by_cases zero : p.length = 0
  · simp [zero]
  let i := p.length-1
  have len : i+1 = p.length := by unfold i;omega
  have bit {v} (pre : p <+: v) :
      ((signs A v).take p.length)[i]? = some true ↔ A p ≠ (A v).take p.length := by
    have lt : i < v.length := len.trans_le pre.length_le
    rw [List.getElem?_take_of_lt (show i < p.length by omega),
      ← List.getElem_eq_iff (by simpa using lt),signs_at _ _ lt,len,
      ← List.prefix_iff_eq_take.mp pre]
  have same := bit px
  rw [agree,bit py] at same
  have cases := three m List.prefix_rfl px py
  rw [List.take_of_length_le (show (A p).length ≤ p.length by simp)] at cases
  rcases cases with e|e|e
  · exact e.symm.trans (of_not_not fun ne => same.mp ne e)
  · exact (of_not_not fun ne => same.mpr ne e).symm.trans e
  exact e

omit [Alphabet β] in
private theorem same_history (m : A.HasPrefixMenu 2 0) (w : Word α) (a : α)
    (k : ℕ) (le : k ≤ w.length) :
    (signs A w).take k = (signs A (w ++ [a])).take k ↔
      (A w).take k = (A (w ++ [a])).take k := by
  have pre := List.take_prefix k w
  constructor
  · simpa only [List.length_take_of_le le] using
      unique m pre (pre.trans (List.prefix_append w [a]))
  intro eq
  apply List.ext_getElem (by simp [le];omega)
  intro j hj _
  have lt : j < k := hj.trans_le (List.length_take_le ..)
  rw [List.getElem_take,List.getElem_take]
  apply Bool.eq_iff_iff.mpr
  rw [signs_at _ _ (lt.trans_le le),signs_at _ _ (by simp;omega),
    List.take_append_of_le_length (lt.trans_le le),shorter lt eq]

omit [Alphabet β] in
theorem jump_signs (m : A.HasPrefixMenu 2 0) (a : α) : jump (signs A) a = jump A a := by
  apply advice_eq_iff
  funext w
  apply List.ext_getElem (by simp)
  intro i hi _
  have lt : i < w.length := by simpa using hi
  apply Bool.eq_iff_iff.mpr
  rw [List.getElem_eq_iff,List.getElem_eq_iff,jump_at _ _ _ lt,jump_at _ _ _ lt]
  exact and_congr (same_history m w a i lt.le) (not_congr (same_history m w a _ lt))

theorem signs_chunked_iff {B : Advice Bool β} (cl : B.rt_closed) (m : B.HasPrefixMenu 2 0) :
    (signs B).IsChunked ↔ ∀ a, (jump B a).IsChunked :=
  ⟨fun h a => jump_signs m a ▸ jump_chunked h a,signs_of_jumps cl m⟩

variable [Alphabet α]

/-- Check the proposed history bits, returning blanks on failure. -/
noncomputable def checked (A : Advice α β) (b : β) :=
  ((broadcastLanguage (signs A).graph_language).zip (A.lift Prod.fst)).map
    fun x => if x.1 then x.2 else b

open Classical in
omit [Alphabet β] in
private theorem checked_apply (A : Advice α β) (b : β) (w : Word (α × Bool)) :
    checked A b w = if w.map Prod.snd = signs A (w.map Prod.fst) then A (w.map Prod.fst)
      else List.replicate w.length b := by
  have test : w ∈ (signs A).graph_language ↔ w.map Prod.snd = signs A (w.map Prod.fst) := Iff.rfl
  split <;> rename_i h <;> apply List.ext_getElem (by simp) <;>
    intro i _ _ <;> simp [checked,broadcastLanguage,lift,test,h]

private theorem checking (cl : A.rt_closed) :
    Nonempty (broadcastLanguage (signs A).graph_language).IsTwoStageAdvice := by
  have test : Test fun v => v ∈ A.graph_language := Test.iff_rt.mpr (A.graph_language_in_ca_rt cl)
  have read : (signs A).rt_closed := rt_closed_compose_rt_closed _ _
    (A.rt_closed_retainInput cl) (flags_two test.neg).some.rt_closed
  exact ⟨broadcastLanguage_two_stage_of_language_rt _ ((signs A).graph_language_in_ca_rt read)⟩

theorem checked_closed (cl : A.rt_closed) (b : β) : Nonempty (checked A b).rt_closed := by
  have lifted : (A.lift (Prod.fst : α × Bool → α)).rt_closed :=
    rt_closed_compose_rt_closed _ _ (UniformLocal.letterwise_simulatable Prod.fst).toRtClosed cl
  exact ⟨rt_closed_compose_rt_closed _ _ (rt_closed_zip _ _ (checking cl).some.rt_closed lifted)
    (UniformLocal.letterwise_simulatable _).toRtClosed⟩

theorem checked_chunked (h : A.IsChunked) (b : β) : (checked A b).IsChunked :=
  restartable_iff_chunked.mp (((WithRestarts.twoStage
    (checking h.closed_and_menu.1.some).some).zip ((restartable_iff_chunked.mpr h).lift Prod.fst)).map _)

omit [Alphabet β] in
theorem checked_live (m : A.HasPrefixMenu 2 0) (b : β) : (checked A b).HasLiveMenu b 0 := by
  intro v
  let ok := fun w : Word (α × Bool) => w.map Prod.snd = signs A (w.map Prod.fst)
  have valid {w} (live : checked A b w ≠ List.replicate w.length b) : ok w := by
    rw [checked_apply] at live
    split at live
    · assumption
    contradiction
  by_cases hit : ∃ x, v <+: x ∧ ok x
  · obtain ⟨x,vx,good⟩ := hit
    refine ⟨(A (x.map Prod.fst)).take (v.map Prod.fst).length,fun s live => ?_⟩
    have tag {w} (pre : v <+: w) (right : ok w) :
        (signs A (w.map Prod.fst)).take (v.map Prod.fst).length = v.map Prod.snd := by
      rw [← right,List.length_map,← List.map_take,← List.prefix_iff_eq_take.mp pre]
    have yes := valid live
    have eq := unique m (vx.map Prod.fst) ((List.prefix_append v s).map Prod.fst)
      ((tag vx good).trans (tag (List.prefix_append ..) yes).symm)
    rw [eq,checked_apply,ite_eq_left yes]
    exact ⟨List.take_prefix ..,by simp⟩
  exact ⟨[],fun s live => (hit ⟨_,List.prefix_append v s,valid live⟩).elim⟩

theorem recover (b : β) (code : (signs A).IsChunked) (reader : (checked A b).IsChunked) :
    A.IsChunked := by
  have raw : WithRestarts (identity α) := by
    simpa [identity] using WithRestarts.letterwise (id : α → α)
  have eq : (signs A).retainInput.compose (checked A b) = A := by
    apply advice_eq_iff
    funext w
    change checked A b ((signs A).retainInput w) = _
    rw [checked_apply,retainInput_snd,retainInput_fst,ite_eq_left rfl]
  rw [← eq]
  exact restartable_iff_chunked.mp
    ((raw.zip (restartable_iff_chunked.mpr code)).comp (restartable_iff_chunked.mpr reader))

end TwoHistories

open TwoHistories in
/-- Split a particular two-history advice into two one-site markers and
one live advice. All three readers are necessary as well as sufficient. -/
theorem chunked_iff_jumps_and_checked {β : Type} [Alphabet β] {A : Advice Bool β}
    (cl : A.rt_closed) (m : A.HasPrefixMenu 2 0) (b : β) :
    A.IsChunked ↔ (∀ a, (jump A a).IsChunked) ∧ (checked A b).IsChunked :=
  ⟨fun h => ⟨jump_chunked h,checked_chunked h b⟩,
    fun ⟨jumps,reader⟩ => recover b ((signs_chunked_iff cl m).mpr jumps) reader⟩

open TwoHistories in
/-- No language collapse is needed for this split. In particular the
second condition asks for a *single mark*, not an arbitrary second word. -/
theorem two_converse_iff_live_and_oneSite :
    (∀ A : Advice Bool Bool, A.rt_closed → A.HasPrefixMenu 2 0 → A.IsChunked) ↔
    (∀ A : Advice Bool Bool, A.rt_closed → A.HasLiveMenu false 0 → A.IsChunked) ∧
    (∀ M : Advice Bool Bool, M.rt_closed → M.OneSite → M.IsChunked) := by
  refine ⟨fun h => ⟨fun A cl m => h A cl m.prefixMenu,fun M cl m => h M cl m.prefixMenu⟩,?_⟩
  rintro ⟨live,site⟩ A cl m
  exact recover false (signs_of_jumps cl m fun a =>
    site _ (jump_closed cl a).some (oneSite m a))
    (live_converse_iff_binary.mpr live _ _ _ false (checked_closed cl false).some
      (checked_live m false))

end CellularAutomata.Advice
