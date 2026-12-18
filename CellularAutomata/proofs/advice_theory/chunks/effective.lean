import CellularAutomata.proofs.advice_theory.chunks.menu
import CellularAutomata.proofs.advice_theory.fuel.graph

/-!
# Computing a menu at a single prefix

After allowing positive slack, only suffixes of length at most the
prefix length need examination. Search lists of at most `K` predictions
of at most that length, then add the empty prediction. Unlike an RT
probe, this procedure is not required to meet a real-time deadline.
-/

namespace CellularAutomata.Advice

namespace MenuSearch

variable {α β : Type}

private def extend (letters : List α) (rows : List (Word α)) :=
  [] :: letters.flatMap fun a => rows.map (a :: ·)

private def words (letters : List α) (n : ℕ) := (extend letters)^[n] [[]]

private theorem mem_words (letters : List α) (w : Word α) (n : ℕ) :
    w ∈ words letters n ↔ w.length ≤ n ∧ ∀ a ∈ w, a ∈ letters := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    rw [show words letters (n+1) = extend letters (words letters n) from
      Function.iterate_succ_apply' ..]
    cases w <;> simp [extend,ih,and_comm,and_assoc,and_left_comm]

private theorem words_primrec [Primcodable α] : Primrec₂ (words (α := α)) := by
  apply Primrec.nat_iterate .snd (.const [[]]) (h := fun x => extend x.1)
  unfold Primrec₂ extend
  apply Primrec.list_cons.comp (.const [])
  apply Primrec.list_flatMap (Primrec.fst.comp .fst)
  unfold Primrec₂
  exact Primrec.list_map (Primrec.snd.comp .fst) (Primrec.list_cons.comp
    (Primrec.snd.comp .fst) .snd).to₂

variable [DecidableEq β] (A : Advice α β) (c : ℕ) (letters : List α)

private def check (p : Word α) (m : List (Word β)) :=
  (words letters p.length).all fun s => m.any fun u =>
    decide (u = (A (p ++ s)).take u.length ∧ p.length - c*s.length ≤ u.length)

private theorem check_iff (all : ∀ a, a ∈ letters) (p : Word α) (m : List (Word β)) :
    check A c letters p m ↔ ∀ s : Word α, s.length ≤ p.length →
      ∃ u ∈ m, u <+: A (p ++ s) ∧ p.length - c*s.length ≤ u.length := by
  simp only [check,List.all_eq_true,mem_words,all,implies_true,and_true,
    List.any_eq_true,decide_eq_true_eq,List.prefix_iff_eq_take]

private theorem check_primrec [Primcodable α] [Primcodable β] (ha : Primrec A.f) :
    Primrec₂ (check A c letters) := by
  apply Primrec.list_all (words_primrec.comp (.const letters) (Primrec.list_length.comp .fst))
  unfold Primrec₂
  apply Primrec.list_any (Primrec.snd.comp .fst)
  unfold Primrec₂
  have p : Primrec fun z : ((Word α × List (Word β)) × Word α) × Word β => z.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp .fst)
  have s : Primrec fun z : ((Word α × List (Word β)) × Word α) × Word β => z.1.2 :=
    Primrec.snd.comp .fst
  have output := ha.comp (Primrec.list_append.comp p s)
  have depth := Primrec.nat_sub.comp (Primrec.list_length.comp p)
    (Primrec.nat_mul.comp (.const c) (Primrec.list_length.comp s))
  exact ((Primrec.eq.comp .snd (Primrec.list_take.comp (Primrec.list_length.comp .snd)
    output)).and (Primrec.nat_le.comp depth (Primrec.list_length.comp .snd))).decide

theorem short_primrec [Finite α] [Primcodable α] [Primcodable β] (ha : Primrec A.f) :
    PrimrecRel fun p (m : List (Word β)) => ∀ s : Word α, s.length ≤ p.length →
      ∃ u ∈ m, u <+: A (p ++ s) ∧ p.length - c*s.length ≤ u.length := by
  obtain ⟨input,_,all⟩ := Finite.exists_univ_list α
  exact (Primrec.eq.comp (check_primrec A c input ha) (.const true)).of_eq
    fun _ => check_iff A c input all _ _

end MenuSearch

open MenuSearch

variable {α β : Type} [Alphabet α] [Alphabet β] [Primcodable α] [Primcodable β]
  {A : Advice α β} {K c : ℕ}

theorem HasPrefixMenu.primrec (h : A.HasPrefixMenu K c) (ha : Primrec A.f) :
    ∃ menus : Word α → List (Word β), Primrec menus ∧ ∀ p, (menus p).length ≤ K+1 ∧
      ∀ s : Word α, ∃ u ∈ menus p, u <+: A (p ++ s) ∧
        p.length - max c 1*s.length ≤ u.length := by
  obtain ⟨input,_,all⟩ := Finite.exists_univ_list α
  obtain ⟨output,_,full⟩ := Finite.exists_univ_list β
  let pool := fun p : Word α => words (words output p.length) K
  let index := fun p => (pool p).findIdx (check A c input p)
  have enum : Primrec pool := words_primrec.comp
    (words_primrec.comp (.const output) Primrec.list_length) (.const K)
  have search : Primrec index := Primrec.list_findIdx enum (check_primrec A c input ha)
  refine ⟨fun p => [] :: (pool p).getD (index p) [],
    Primrec.list_cons.comp (.const []) ((Primrec.list_getD []).comp enum search),fun p => ?_⟩
  have found : index p < (pool p).length := by
    obtain ⟨m,size,hit⟩ := h p
    apply List.findIdx_lt_length_of_exists
    refine ⟨m.toList.map (List.take p.length),(mem_words ..).mpr ⟨by simpa using size,?_⟩,
      (check_iff A c input all ..).mpr ?_⟩
    · intro v hv
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
      exact (mem_words ..).mpr ⟨by simp,fun a _ => full a⟩
    · intro s _
      obtain ⟨u,hu,pre,len⟩ := hit s
      exact ⟨_,List.mem_map_of_mem (Finset.mem_toList.mpr hu),
        (pre.take p.length).trans (List.take_prefix ..),by rw [List.length_take];omega⟩
  dsimp only
  rw [List.getD_eq_getElem _ _ found]
  refine ⟨Nat.succ_le_succ ((mem_words ..).mp (List.getElem_mem found)).1,fun s => ?_⟩
  by_cases short : s.length ≤ p.length
  · obtain ⟨u,hu,pre,len⟩ := (check_iff A c input all ..).mp
      (List.findIdx_getElem (w := found)) s short
    exact ⟨u,List.mem_cons_of_mem _ hu,pre,
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (le_max_left ..)) _).trans len⟩
  · have := Nat.le_mul_of_pos_left s.length (show 0 < max c 1 by omega)
    exact ⟨[],List.mem_cons_self,List.nil_prefix,by simp;omega⟩

/-- Under strong closure, effectiveness *without* a time bound adds
nothing to the menu condition. This does not give observable updates. -/
theorem prefixMenu_iff_primrec (cl : A.rt_closed) :
    (∃ K c, A.HasPrefixMenu K c) ↔
    ∃ (K c : ℕ) (menus : Word α → List (Word β)), Primrec menus ∧
      ∀ p, (menus p).length ≤ K ∧ ∀ s : Word α,
        ∃ u ∈ menus p, u <+: A (p ++ s) ∧ p.length - c*s.length ≤ u.length := by
  constructor
  · rintro ⟨K,c,h⟩
    exact ⟨K+1,max c 1,h.primrec (A.primrec_of_rt_closed cl)⟩
  · rintro ⟨K,c,m,_,spec⟩
    refine ⟨K,c,fun p => ⟨(m p).toFinset,(List.toFinset_card_le _).trans (spec p).1,?_⟩⟩
    simpa only [List.mem_toFinset] using (spec p).2

end CellularAutomata.Advice
