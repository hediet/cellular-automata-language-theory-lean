import CellularAutomata.proofs.advice_theory.marked_prefix.delayed_reflection
import CellularAutomata.proofs.uniform_local.pipelines

/-!
# Delaying a prefix by a marked round trip

The outgoing stream reaches cell `a` after `1+2*a` ticks. A permanent
mark there sends it back at unit speed. Neither the alphabet nor the
machine depends on the delay, and the trace before the first return
consists of blanks.
-/

namespace CellularAutomata.UniformLocal.Pace.Delay

open CellAutomaton MarkedPrefix.DelayedReflection

variable {X α β : Type} [Alphabet X]

private abbrev Cell (X : Type) := Bool × State (X × Bool) × Option X

private def send (s : Cell X) : Option X :=
  if s.1 then s.2.1.upper.map Prod.fst else s.2.2

def channel (X : Type) [Alphabet X] : CArtTransducer (X × Bool) (Option X) where
  Q := Cell X
  embed x := (x.any Prod.snd,embed x,none)
  δ l c r := (c.1,step l.2.1 c.2.1 r.2.1,send r)
  project := send

private theorem tracks (w : Word (X × Bool)) (t : ℕ) (p : ℤ) :
    ((channel X).nextt w t p).1 = (word_to_config w p).any Prod.snd ∧
    ((channel X).nextt w t p).2.1 = (ca (X × Bool)).nextt w t p := by
  induction t generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    refine ⟨(ih p).1,?_⟩
    change step (((channel X).nextt w t (p-1)).2.1) (((channel X).nextt w t p).2.1)
      (((channel X).nextt w t (p+1)).2.1) = _
    rw [(ih _).2,(ih _).2,(ih _).2]
    rfl

private theorem relay (w : Word (X × Bool)) (a : ℕ) (inside : a < w.length)
    (mark : ∀ j (hj : j ≤ a), (w[j]'(by omega)).2 = decide (j = a))
    (t p : ℕ) (le : p ≤ a) :
    (channel X).comp w t p =
      if 1+3*a ≤ t+p then (word_to_config w (↑(t+p-(1+3*a) : ℕ))).map Prod.fst
      else none := by
  induction t generalizing p with
  | zero =>
    rw [ite_eq_right (by omega)]
    change (if _ then (none : Option (X × Bool)).map Prod.fst else none) = _
    split <;> rfl
  | succ t ih =>
    change send ((channel X).nextt w (t+1) p) = _
    rw [send,(tracks _ _ _).1,word_to_config_natcast_eq (show p < w.length by omega)]
    simp only [Option.any_some,mark p le,decide_eq_true_eq]
    split
    next eq =>
      subst p
      rw [(tracks _ _ _).2,(delay_upper_spec w (List.ne_nil_of_length_pos (by omega)) _ _).2,
        expectedUpper]
      split_ifs <;> first | rfl | omega | (congr 3;omega)
    next ne =>
      rw [nextt_succ,next_apply]
      change (channel X).comp w t ((p:ℤ)+1) = _
      rw [show (p:ℤ)+1 = ↑(p+1 : ℕ) by omega,ih (p+1) (by omega),
        show t+(p+1) = t+1+p by omega]

theorem delayed (w : Word (X × Bool)) (a r : ℕ) (room : 1+3*a+r ≤ w.length)
    (mark : ∀ j (hj : j ≤ a), (w[j]'(by omega)).2 = decide (j = a)) :
    ((channel X).advice w).take (1+3*a+r) =
      List.replicate (1+3*a) none ++ ((w.map Prod.fst).take r).map some := by
  apply List.ext_getElem (by simp;omega)
  intro i hi _
  have bound : i < 1+3*a+r := by simp at hi;omega
  simp only [CArtTransducer.advice,trace_rt,List.getElem_take,List.getElem_map,
    List.getElem_range,trace_eq_comp,← Int.natCast_zero,relay w a (by omega) mark i 0
      (Nat.zero_le _),Nat.add_zero]
  split
  next h =>
    rw [word_to_config_natcast_eq (show i-(1+3*a) < w.length by omega),
      List.getElem_append_right (by simp;omega)]
    simp
  next h => rw [List.getElem_append_left (by simp;omega),List.getElem_replicate]

variable [Alphabet α] [Alphabet β]

abbrev Input (α : Type) := α × Bool
abbrev Answer (α β : Type) := (α × β) × Option (α × β)

private def raw (A : Advice α β) := A.retainInput.lift (Prod.fst : Input α → α)
private def tag (α : Type) : Advice (Input α) Bool := ⟨List.map Prod.snd,by simp⟩

def both (A : Advice α β) : Advice (Input α) (Answer α β) :=
  (raw A).zip (((raw A).zip (tag α)).compose (channel (α × β)).advice)

theorem uniform {A : Advice α β} (h : A.IsUniformlyLocallySimulatable) :
    (both A).IsUniformlyLocallySimulatable := by
  have first : (raw A).IsUniformlyLocallySimulatable :=
    (letterwise_simulatable (Prod.fst : Input α → α)).comp h.retainInput
  exact first.zip ((first.zip (letterwise_simulatable Prod.snd)).comp (channel _).simulatable)

def select (late : Bool) (y : Input α × Answer α β) :=
  if late then y.2.2 else some y.2.1

theorem read (A : Advice α β) (w : Word (Input α)) (r a : ℕ) (late : Bool)
    (room : (if late then 1+3*a else 0)+r ≤ w.length)
    (mark : late = true → ∀ j ≤ a, ∀ h : j < w.length, (w[j]'h).2 = decide (j = a)) :
    (((both A).retainInput w).take ((if late then 1+3*a else 0)+r)).map (select late) =
      List.replicate (if late then 1+3*a else 0) none ++
        ((A.retainInput (w.map Prod.fst)).take r).map some := by
  rw [List.map_take]
  have erase : ((both A).retainInput w).map Prod.snd = both A w := Advice.retainInput_snd ..
  cases late with
  | false =>
    have same : ((both A).retainInput w).map (select false) = (raw A w).map some := by
      rw [show select (α := α) (β := β) false = some ∘ Prod.fst ∘ Prod.snd from rfl,
        ← List.map_map,← List.map_map,erase,both,Advice.zip_apply,List.map_fst_zip (by simp)]
    rw [same,← List.map_take,ite_eq_right (by decide : ¬false = true),zero_add]
    rfl
  | true =>
    let v := ((raw A).zip (tag α)) w
    have len : v.length = w.length := advice_len ..
    have same : ((both A).retainInput w).map (select true) = (channel _).advice v := by
      rw [show select (α := α) (β := β) true = Prod.snd ∘ Prod.snd from rfl,
        ← List.map_map,erase,both,Advice.zip_apply,List.map_snd_zip (by simp)]
      rfl
    have flags (j : ℕ) (le : j ≤ a) : (v[j]'(by simp at room;omega)).2 = decide (j = a) := by
      simp only [v,Advice.zip_apply,tag,List.getElem_zip,List.getElem_map]
      exact mark rfl j le _
    rw [ite_eq_left (rfl : true = true),same,delayed v a r (by simpa [len] using room) flags]
    rw [show v = raw A w ⨂ tag α w from rfl,List.map_fst_zip (by simp)]
    rfl

end CellularAutomata.UniformLocal.Pace.Delay
