import CellularAutomata.proofs.advice_theory.chunks.spatial
import CellularAutomata.proofs.advice_theory.chunks.projection
import CellularAutomata.proofs.advice_theory.compress_n_is_rt_advice

/-!
# The plain converse, already with two predictions

Supply the input twice, once in order and once packed two letters per
cell, and return blanks on inconsistent copies. The guard is an ordinary
RT language. For a prefix of length `k`, either all `2*k` packed slots
are full (so a valid suffix must be at least as long as the prefix), or
the entire valid input is known. A blank prediction covers invalid words.
-/

namespace CellularAutomata.Chunks.PackedCopy

open MenuTests Separation.Blocks

variable {α β : Type}

abbrev Tape (α : Type) := α × Option α × Option α

def Valid (v : Word (Tape α)) :=
  expand (v.map Prod.snd) = (v.map Prod.fst).map some ++ List.replicate v.length none

private def erase (v : Word (Option α)) := v.flatMap Option.toList

private theorem erase_padded (w : Word α) (k : ℕ) :
    erase (w.map some ++ List.replicate k none) = w := by
  have blank : (List.replicate k (none : Option α)).flatMap Option.toList = [] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.flatMap_cons,ih];rfl
  rw [erase,List.flatMap_append,blank,List.append_nil,List.flatMap_map]
  exact List.flatMap_singleton' w

theorem valid_rt [Alphabet α] : Test (Valid (α := α)) := by
  have shape : Test fun v : Word (Tape α) => ∃ (p : Word α) (k : ℕ),
      expand (v.map Prod.snd) = p.map some ++ List.replicate k none :=
    Test.padded.packed.pull Prod.snd
  have same : Test fun v : Word (Tape α) => erase (expand (v.map Prod.snd)) = v.map Prod.fst := by
    simp only [erase,expand,List.flatMap_assoc,List.map_eq_flatMap]
    exact Test.equal _ _
  refine (shape.conj same).congr fun v => ?_
  constructor
  · rintro ⟨⟨p,k,eq⟩,e⟩
    rw [eq,erase_padded] at e
    subst p
    have len := congrArg List.length eq
    simp only [length,List.length_map,List.length_append,List.length_replicate] at len
    rwa [show k = v.length by omega] at eq
  · intro h
    exact ⟨⟨_,_,h⟩,by rw [h,erase_padded]⟩

def copy (α : Type) [Alphabet α] := (Advice.identity α).zip (Advice.compress2 α)

def unpackPrefix (p : Word (Tape α)) := erase (expand (p.map Prod.snd))

theorem unpackPrefix_eq {p s : Word (Tape α)} (ok : Valid (p ++ s)) :
    unpackPrefix p = ((p ++ s).map Prod.fst).take (2*p.length) := by
  have pre : expand (p.map Prod.snd) <+: expand ((p ++ s).map Prod.snd) :=
    ((List.prefix_append p s).map Prod.snd).flatMap _
  rw [ok,List.prefix_iff_eq_take,length,List.length_map] at pre
  rw [unpackPrefix,pre,List.take_append,← List.map_take,List.take_replicate,erase_padded]

theorem valid_copy [Alphabet α] (w : Word α) : Valid (copy α w) := by
  rw [Valid,advice_len,copy,Advice.zip_apply,Advice.identity_apply,
    List.map_fst_zip (by simp),List.map_snd_zip (by simp)]
  have entry (i : ℕ) (hi : i < 2*w.length) :
      (expand (Advice.compress2 α w))[i]? = some w[i]? := by
    let j := i/2
    have hj : j < w.length := by unfold j;omega
    have h := pair (Advice.compress2 α w) j
    rw [show (2:ℤ)*j = ↑(2*j:ℕ) by omega,show (↑(2*j:ℕ):ℤ)+1 = ↑(2*j+1:ℕ) by omega,
      word_to_config_natcast_eq (show j < (Advice.compress2 α w).length by simpa using hj),
      lookup,lookup] at h
    simp only [Advice.compress2,List.getElem_map,List.getElem_range,Option.map_some] at h
    rcases show i = 2*j ∨ i = 2*j+1 by unfold j;omega with e|e
    · rw [e];exact h.1
    · rw [e];exact h.2
  apply List.ext_getElem (by simp [length];omega)
  intro i hi _
  have e := entry i (by simpa only [length,advice_len] using hi)
  rw [List.getElem?_eq_getElem hi] at e
  rw [Option.some.inj e]
  by_cases inside : i < w.length
  · rw [List.getElem_append_left (by simpa using inside),List.getElem_map,
      List.getElem?_eq_getElem inside]
  rw [List.getElem_append_right (by simpa using not_lt.mp inside),List.getElem_replicate,
    List.getElem?_eq_none (not_lt.mp inside)]

variable [Alphabet β] {A : Advice α β}

open Classical in
noncomputable def guard (A : Advice α β) : Advice (Tape α) β where
  f v := if Valid v then A (v.map Prod.fst) else List.replicate v.length default
  len v := by split <;> simp

theorem menu (A : Advice α β) : (guard A).HasPrefixMenu 2 1 := by
  classical
  intro p
  let raw := unpackPrefix p
  let yes := if raw.length < 2*p.length then A raw else []
  refine ⟨{yes,List.replicate p.length default},(Finset.card_insert_le ..).trans
    (by simp),fun s => ?_⟩
  by_cases ok : Valid (p ++ s)
  · let w := (p ++ s).map Prod.fst
    have size : w.length = p.length+s.length := by simp [w]
    have eq : raw = w.take (2*p.length) := unpackPrefix_eq ok
    refine ⟨yes,by simp,?_⟩
    simp only [guard,ite_eq_left ok,yes,eq,List.length_take,size]
    split
    · rw [List.take_of_length_le (by omega : w.length ≤ 2*p.length)]
      exact ⟨List.prefix_rfl,by rw [advice_len];omega⟩
    · exact ⟨List.nil_prefix,by simp;omega⟩
  refine ⟨List.replicate p.length default,by simp,?_,by simp⟩
  simp [guard,ok,List.prefix_replicate_iff]

variable [Alphabet α]

theorem closed (h : A.rt_closed) : Nonempty (guard A).rt_closed := by
  classical
  let L : Language (Tape α) := {v | Valid v}
  let signal := Advice.broadcastLanguage L
  let read := A.lift (Prod.fst : Tape α → α)
  let choose := fun a : Bool × β => if a.1 then a.2 else default
  have test : signal.rt_closed :=
    (Advice.broadcastLanguage_two_stage_of_language_rt L (Test.iff_rt.mp valid_rt)).rt_closed
  have run : read.rt_closed := Advice.rt_closed_compose_rt_closed _ A
    (UniformLocal.letterwise_simulatable Prod.fst).toRtClosed h
  have eq : (signal.zip read).map choose = guard A := by
    apply advice_eq_iff
    funext v
    apply List.ext_getElem (by simp)
    intro i _ _
    have iff : v ∈ L ↔ Valid v := Iff.rfl
    by_cases ok : Valid v <;> simp [choose,signal,iff,Advice.broadcastLanguage,read,
      Advice.lift,guard,ok]
  rw [← eq]
  exact ⟨Advice.rt_closed_compose_rt_closed _ _ (Advice.rt_closed_zip _ _ test run)
    (UniformLocal.letterwise_simulatable choose).toRtClosed⟩

theorem recover (A : Advice α β) : (copy α).compose (guard A) = A := by
  apply advice_eq_iff
  funext w
  change guard A (copy α w) = _
  simp only [guard,ite_eq_left (valid_copy w)]
  rw [copy,Advice.zip_apply,Advice.identity_apply,List.map_fst_zip (by simp)]

noncomputable def recover_time {d : ℕ} (h : (guard A).IsTimeAdvice (fun n => d*n)) :
    A.IsTimeAdvice (fun n => (d+1)*n) := by
  have setup : (copy α).IsTimeAdvice (fun n => 1*n) := by
    simp only [one_mul]
    exact (Advice.identity_isTimeAdvice _).zip Advice.compress2_is_n_time_advice
  have run := Spatial.sequence setup h
  rw [recover,show (fun n : ℕ => 1*n + d*n) = (fun n => (d+1)*n) by funext n;ring] at run
  exact run

theorem spatial (h : (guard A).IsChunked) :
    Nonempty (A.IsTimeAdvice (fun n => 6*n)) :=
  ⟨recover_time h.spatial.some⟩

end CellularAutomata.Chunks.PackedCopy

namespace CellularAutomata.Advice

open Chunks

/-- Even the `K=2, c=1` converse would give every strongly RT-closed
advice a spatial LT implementation. No width bound on the resulting
chunked presentation is needed. -/
theorem lt_of_two_menu_converse {α β : Type} [Alphabet α] [Alphabet β]
    (claim : ∀ B : Advice (PackedCopy.Tape α) β,
      B.rt_closed → B.HasPrefixMenu 2 1 → B.IsChunked)
    {A : Advice α β} (closed : A.rt_closed) : Nonempty A.IsLtAdvice :=
  ⟨Spatial.linear (PackedCopy.spatial
    (claim _ (PackedCopy.closed closed).some (PackedCopy.menu A))).some⟩

end CellularAutomata.Advice
