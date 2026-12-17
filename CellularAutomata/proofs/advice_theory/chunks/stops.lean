import CellularAutomata.proofs.advice_theory.chunks.preparation
import CellularAutomata.proofs.advice_theory.local_horizon.fusion.deadline

/-!
# Locations and deadlines for the marked packets

Put packet `p` at the chunk containing output position `q*p`. Two packet
starts are at least two cells apart. Since the remaining chunks must
supply the entire remaining output, the leftward trip meets the deadline.
-/

namespace CellularAutomata.Chunks

open LocalHorizon

variable {X Γ : Type} {q : ℕ}

structure Stops (v : Word (Option (Packet q Γ))) (y : Word Γ) where
  pos : ℕ → ℕ
  len : y.length = v.length
  inside : ∀ p, q*p < v.length → p ≤ pos p ∧ pos p < v.length
  gap : ∀ p, q*(p+1) < v.length → pos p + 2 ≤ pos (p+1)
  bound : ∀ p, q*p < v.length → pos p - p ≤ (q-1)*packetCount q v.length
  here : ∀ p, q*p < v.length → v[pos p]? = some (some (block q y (q*p)))
  clear : ∀ p, q*p < v.length → ∀ j < pos p, (∀ r, p = r+1 → pos r < j) →
    v[j]? = some none

variable (f : X → Word Γ) (x : Word X)

private theorem increasing : Monotone (start f x) := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases h : j < x.length
  · rw [start_succ f x h]; omega
  simp [start,List.take_of_length_le (show x.length ≤ j by omega),
    List.take_of_length_le (show x.length ≤ j+1 by omega)]

private theorem total : start f x x.length = (x.flatMap f).length := by simp [start]

private theorem locate (i : ℕ) (hi : i < (x.flatMap f).length) :
    ∃ j, j < x.length ∧ start f x j ≤ i ∧ i < start f x (j+1) := by
  have hit : ∃ j, i < start f x j := ⟨_,by rwa [total]⟩
  have ok := Nat.find_spec hit
  have le := Nat.find_min' hit (show i < start f x x.length by rwa [total])
  cases e : Nat.find hit with
  | zero =>
    rw [e] at ok
    simp [start] at ok
  | succ j =>
    have prev := Nat.find_min hit (show j < Nat.find hit by omega)
    exact ⟨j,by omega,le_of_not_gt prev,e ▸ ok⟩

private theorem limit (h : ∀ a, (f a).length ≤ q) (v : Word X) :
    (v.flatMap f).length ≤ q*v.length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := h a
    omega

private theorem early [NeZero q] (h : ∀ a, (f a).length ≤ q)
    (len : (x.flatMap f).length = x.length) {j p : ℕ} (hj : j < x.length)
    (lo : start f x j ≤ q*p) (hi : q*p < start f x (j+1)) :
    p ≤ j ∧ j-p ≤ (q-1)*packetCount q x.length := by
  have first := limit f h (x.take (j+1))
  rw [List.length_take,min_eq_left hj] at first
  have pj : p ≤ j := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hi.trans_le first))
  have last : x.length ≤ q*p + q*(x.length-j) := by
    have tail := limit f h (x.drop j)
    rw [List.length_drop] at tail
    have add := congrArg (fun l => (l.flatMap f).length) (List.take_append_drop j x)
    simp only [List.flatMap_append,List.length_append,len] at add
    unfold start at lo
    omega
  have pos := NeZero.pos q
  have room := Nat.mul_le_mul_left (q-1) (Fusion.length_le_packetCount_mul q x.length pos)
  rw [Nat.mul_sub] at last
  have small := Nat.mul_le_mul_left q hj.le
  refine ⟨pj,Nat.le_of_mul_le_mul_left ?_ pos⟩
  rw [Nat.mul_sub,← Nat.mul_assoc,Nat.mul_comm q (q-1),Nat.mul_assoc]
  apply le_trans _ room
  rw [Nat.sub_one_mul]
  omega

theorem stops [Alphabet X] [Alphabet Γ] [NeZero q]
    (width : ∀ a, 2*(f a).length ≤ q) (len : (x.flatMap f).length = x.length) :
    Nonempty (Stops ((prepare f q).advice x) (x.flatMap f)) := by
  choose pos hpos using fun p : ℕ => show ∃ j, q*p < x.length →
      j < x.length ∧ start f x j ≤ q*p ∧ q*p < start f x (j+1) from by
    by_cases h : q*p < x.length
    · obtain ⟨j,hj⟩ := locate f x _ (h.trans_eq len.symm)
      exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun hp => (h hp).elim⟩
  have small (a) : (f a).length ≤ q := by have := width a;omega
  have ready (p) (hp : q*p < x.length) :=
    early f x small len (hpos p hp).1 (hpos p hp).2.1 (hpos p hp).2.2
  refine ⟨⟨pos,by rw [advice_len,len],?_,?_,?_,?_,?_⟩⟩
  all_goals simp only [advice_len]
  · exact fun p hp => ⟨(ready p hp).1,(hpos p hp).1⟩
  · intro p hp
    have prev := hpos p ((Nat.mul_le_mul_left q (Nat.le_succ p)).trans_lt hp)
    obtain ⟨hs,_,after⟩ := hpos (p+1) hp
    by_contra! short
    have le : start f x (pos (p+1)) ≤ start f x (pos p+1) :=
      increasing f x (by omega)
    rw [start_succ f x prev.1] at le
    rw [start_succ f x hs,Nat.mul_succ] at after
    have := width x[pos p]
    have := width x[pos (p+1)]
    omega
  · exact fun p hp => (ready p hp).2
  · intro p hp
    obtain ⟨hj,lo,hi⟩ := hpos p hp
    rw [start_succ f x hj] at hi
    rw [List.getElem?_eq_getElem (by simpa using hj)]
    rcases prepare_at (q := q) f x hj with ⟨_,no⟩|⟨i,eq,h,mod⟩
    · exact (no (q*p-start f x (pos p)) (by omega)
        (by rw [Nat.add_sub_of_le lo,Nat.mul_mod_right])).elim
    obtain ⟨r,hr⟩ := Nat.dvd_of_mod_eq_zero mod
    have size := small x[pos p]
    have same : r = p := by
      rcases lt_trichotomy r p with lt|e|gt
      · have := Nat.mul_le_mul_left q lt
        rw [Nat.mul_succ] at this
        omega
      · exact e
      · have := Nat.mul_le_mul_left q gt
        rw [Nat.mul_succ] at this
        omega
    rw [eq,hr,same]
  · intro p hp j hj prev
    obtain ⟨bound,lo,_⟩ := hpos p hp
    have valid := hj.trans bound
    rw [List.getElem?_eq_getElem (by simpa using valid)]
    rcases prepare_at (q := q) f x valid with ⟨no,_⟩|⟨i,_,h,mod⟩
    · rw [no]
    have before := (increasing f x hj).trans lo
    rw [start_succ f x valid] at before
    obtain ⟨r,hr⟩ := Nat.dvd_of_mod_eq_zero mod
    have lt : r < p := Nat.lt_of_mul_lt_mul_left (show q*r < q*p by omega)
    obtain _|p := p
    · omega
    have low := (hpos p ((Nat.mul_le_mul_left q (Nat.le_succ p)).trans_lt hp)).2.2.trans_le
      (increasing f x (prev p rfl))
    have := Nat.mul_le_mul_left q (Nat.le_of_lt_succ lt)
    omega

end CellularAutomata.Chunks
