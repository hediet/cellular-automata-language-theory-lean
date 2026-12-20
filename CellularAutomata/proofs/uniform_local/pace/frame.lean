import CellularAutomata.proofs.uniform_local.pace.stem
import CellularAutomata.proofs.uniform_local.rays

/-!
# Paths through the last two frames of a stem

Follow a path through the actual expressions of an opaque table. If it
never visits either frame just before a cut, its base must be among the
expressions evaluated after the cut. The latter include intermediate
expressions, but on the two earlier frames only genuine registers count.
-/

namespace CellularAutomata.UniformLocal.Pace.Frame

open Diagonal
open UnitRate (row at_dir run_step)

variable {α β R X I : Type}

private def strip [DecidableEq X] (J : Finset ℕ) (f : ℕ → ℤ → Finset X) :=
  J.biUnion fun r => (Finset.range (r+1) ×ˢ (Finset.univ : Finset Bool)).biUnion fun z =>
    let p : ℤ := ↑r-z.1
    f z.1 (if z.2 then p else -1-p)

private theorem mem_strip [DecidableEq X] {J : Finset ℕ} {f : ℕ → ℤ → Finset X} {x : X} :
    x ∈ strip J f ↔ ∃ t p, frame t p ∈ J ∧ x ∈ f t p := by
  constructor
  · intro h
    obtain ⟨r,hr,s⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨t,b⟩,mem,hx⟩ := Finset.mem_biUnion.mp s
    have le : t < r+1 := Finset.mem_range.mp (Finset.mem_product.mp mem).1
    refine ⟨t,if b then ↑r-t else -1-(↑r-t),?_,hx⟩
    rwa [show frame t (if b then ↑r-t else -1-(↑r-t)) = r by unfold frame;split <;> omega]
  · rintro ⟨t,p,hr,hx⟩
    refine Finset.mem_biUnion.mpr ⟨_,hr,Finset.mem_biUnion.mpr
      ⟨(t,decide (0 ≤ p)),Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (by simp only [frame];omega),Finset.mem_univ _⟩,?_⟩⟩
    have eq : (if decide (0 ≤ p) then ↑(frame t p)-t else -1-(↑(frame t p)-t) : ℤ) = p := by
      simp only [frame,decide_eq_true_eq];split <;> omega
    simpa only [eq] using hx

private theorem strip_size [DecidableEq X] {J : Finset ℕ} {f : ℕ → ℤ → Finset X} {n b : ℕ}
    (small : ∀ t p, (f t p).card ≤ b) (endAt : ∀ r ∈ J, r < n) :
    (strip J f).card ≤ J.card * (n*2*b) := by
  apply Finset.card_biUnion_le_card_mul
  intro r hr
  apply (Finset.card_biUnion_le_card_mul _ _ b (fun _ _ => small _ _)).trans
  rw [Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_bool]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (endAt r hr))

variable [Alphabet β] (T : Table (Option α) (Option β))

private def slots (v : Word α) (t : ℕ) (p : ℤ) :=
  Finset.univ.image fun i => ((T.run v t p).2 i).close

def rim (v : Word α) (k : ℕ) := strip (Finset.Ico (k-2) k) (slots T v)

theorem rim_size (v : Word α) (k : ℕ) :
    (rim T v k).card ≤ 2*(k*2*Fintype.card T.Slot) := by
  apply (strip_size (J := Finset.Ico (k-2) k) (f := slots T v)
    (fun _ _ => Finset.card_image_le.trans_eq Finset.card_univ)
    (fun _ h => (Finset.mem_Ico.mp h).2)).trans
  rw [Nat.card_Ico]
  exact Nat.mul_le_mul_right _ (by omega)

theorem mem_rim {v : Word α} {k : ℕ} {z : Term (Option β)} :
    z ∈ rim T v k ↔ ∃ t p i, frame t p < k ∧ k ≤ frame t p+2 ∧
      ((T.run v t p).2 i).close = z := by
  rw [rim,mem_strip]
  simp only [Finset.mem_Ico,slots,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨t,p,⟨_,lt⟩,i,h⟩;exact ⟨t,p,i,lt,by omega,h⟩
  · rintro ⟨t,p,i,lt,_,h⟩;exact ⟨t,p,⟨by omega,lt⟩,i,h⟩

def evaluated [DecidableEq R] (u : T.Slot → Term (Option β ⊕ R))
    (f : R → Term (Option β ⊕ Empty)) :=
  (expressions T u).image fun z => (z.fill f).close

def work (w : Word α) : ℕ → ℤ → Finset (Term (Option β))
  | 0,p => evaluated T (T.start (word_to_config w p)).2 Empty.elim
  | t+1,p => evaluated T (T.step fun d => (row T w t p d).1).2
      (fun j => (row T w t p j.1).2 j.2)

/-- Expressions on a single frame, charged to its input prefix. -/
def page (w : Word α) (r : ℕ) := strip {r} (work T w)

theorem mem_page {v : Word α} {r : ℕ} {z : Term (Option β)} :
    z ∈ page T v r ↔ ∃ t ≤ r, ∃ b : Bool,
      z ∈ work T v t (if b then (r:ℤ)-t else -1-((r:ℤ)-t)) := by
  simp only [page,strip,Finset.singleton_biUnion,Finset.mem_biUnion,Prod.exists,
    Finset.mem_product,Finset.mem_univ,and_true,Finset.mem_range,Nat.lt_succ_iff]
  grind

theorem page_size [Alphabet α] (w : Word α) {n r : ℕ} (lt : r < n) :
    (page T w r).card ≤ n*2*width T := by
  rw [← one_mul (n*2*width T),← Finset.card_singleton r]
  apply strip_size (J := {r}) (f := work T w) _ (by simpa using lt)
  rintro (_|t) p
  · exact Finset.card_image_le.trans (start_width T _)
  · exact Finset.card_image_le.trans (step_width T _)

private theorem local_work {w : Word α} {t : ℕ} {p : ℤ} :
    work T w t p = work T (w.take (frame t p+1)) t p := by
  by_cases long : frame t p < w.length
  case neg => rw [List.take_of_length_le (by omega)]
  cases t with
  | zero =>
    have same : word_to_config w p = word_to_config (w.take (frame 0 p+1)) p := by
      have len : (w.take (frame 0 p+1)).length = frame 0 p+1 := List.length_take_of_le long
      rw [word_to_config_apply,word_to_config_apply]
      split_ifs <;> first | rfl | rw [List.getElem_take] | (unfold frame at *; omega)
    rw [work,work,same]
  | succ t =>
    have same : row T w t p = row T (w.take (frame (t+1) p+1)) t p := by
      funext d
      rw [at_dir,at_dir]
      have := UnitRate.bounds d
      exact run_before T (List.take_prefix ..) (by rw [List.length_take_of_le long];unfold frame;omega)
    rw [work,work,same]

def after (w : Word α) (k : ℕ) := strip (Finset.Ico k w.length) (work T w)

theorem after_size [Alphabet α] (w : Word α) (k : ℕ) :
    (after T w k).card ≤ (w.length-k)*(w.length*2*width T) := by
  rw [← Nat.card_Ico]
  apply strip_size _ (fun _ h => (Finset.mem_Ico.mp h).2)
  rintro (_|t) p
  · exact Finset.card_image_le.trans (start_width T _)
  · exact Finset.card_image_le.trans (step_width T _)

variable (F : Probe.Paths (Option β) I) (i : I)

private theorem follow [DecidableEq R] (u : Term (Option β ⊕ R))
    (f : R → Term (Option β ⊕ Empty)) (on : F.onPath i (u.fill f).close) :
    (∃ z ∈ u.nodes, (z.fill f).close = F.base i) ∨ ∃ j, F.onPath i (f j).close := by
  induction u with
  | leaf x =>
    cases x with
    | inl b => exact .inl ⟨_,Term.mem_nodes _,F.leaf i b on⟩
    | inr j => exact .inr ⟨j,on⟩
  | node l c r hl hc hr =>
    rw [Term.fill,Term.close] at on
    rcases F.node i _ _ _ on with eq|a|b|d
    · exact .inl ⟨_,Term.mem_nodes _,eq⟩
    · exact (hl a).imp_left fun ⟨z,h,e⟩ => ⟨z,by simp [Term.nodes,h],e⟩
    · exact (hc b).imp_left fun ⟨z,h,e⟩ => ⟨z,by simp [Term.nodes,h],e⟩
    · exact (hr d).imp_left fun ⟨z,h,e⟩ => ⟨z,by simp [Term.nodes,h],e⟩

private theorem link [DecidableEq R] (u : T.Slot → Term (Option β ⊕ R))
    (f : R → Term (Option β ⊕ Empty)) (j : T.Slot) (on : F.onPath i ((u j).fill f).close) :
    F.base i ∈ evaluated T u f ∨ ∃ a, F.onPath i (f a).close := by
  apply (follow F i _ f on).imp_left
  rintro ⟨z,h,e⟩
  exact Finset.mem_image.mpr ⟨z,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩,e⟩

theorem paid {w : Word α} {a t : ℕ} {p : ℤ} {j : T.Slot}
    (inside : frame t p < a) (on : F.onPath i ((T.run w t p).2 j).close) :
    ∃ r < a, F.base i ∈ page T (w.take (r+1)) r := by
  have here {s q} (before : frame s q < a) (mem : F.base i ∈ work T w s q) :
      ∃ r < a, F.base i ∈ page T (w.take (r+1)) r := by
    rw [local_work] at mem
    exact ⟨_,before,mem_strip.mpr ⟨_,_,Finset.mem_singleton_self _,mem⟩⟩
  induction t generalizing p j with
  | zero => exact here inside ((link T F i _ _ _ on).resolve_right (fun ⟨a,_⟩ => a.elim))
  | succ t ih =>
    rw [run_step] at on
    rcases link T F i _ _ _ on with done|⟨a,prev⟩
    · exact here inside done
    rw [at_dir] at prev
    have := UnitRate.bounds a.1
    exact ih (by unfold frame at *;omega) prev

theorem cut {v w : Word α} {k t : ℕ} {p : ℤ} {j : T.Slot} (pre : v <+: w)
    (sub : k ≤ v.length) (inside : frame t p < w.length) (late : k ≤ frame t p+2)
    (on : F.onPath i ((T.run w t p).2 j).close) :
    F.base i ∈ after T w k ∨ ∃ z ∈ rim T v k, F.onPath i z := by
  induction t using Nat.strong_induction_on generalizing p j with
  | ind t ih =>
    by_cases before : frame t p < k
    · rw [run_before T pre (before.trans_le sub)] at on
      exact .inr ⟨_,(mem_rim T).mpr ⟨_,p,j,before,late,rfl⟩,on⟩
    have paid : F.base i ∈ work T w t p → F.base i ∈ after T w k :=
      fun mem => mem_strip.mpr ⟨t,p,Finset.mem_Ico.mpr ⟨not_lt.mp before,inside⟩,mem⟩
    cases t with
    | zero =>
      exact .inl (paid ((link T F i (T.start (word_to_config w p)).2 Empty.elim j on).resolve_right
        (fun ⟨a,_⟩ => a.elim)))
    | succ t =>
      rw [run_step] at on
      rcases link T F i (T.step fun d => (row T w t p d).1).2
        (fun a => (row T w t p a.1).2 a.2) j on with done|⟨a,prev⟩
      · exact .inl (paid done)
      rw [at_dir] at prev
      have := UnitRate.bounds a.1
      exact ih t (Nat.lt_succ_self _) (by unfold frame at *;omega) (by unfold frame at *;omega) prev

end CellularAutomata.UniformLocal.Pace.Frame
