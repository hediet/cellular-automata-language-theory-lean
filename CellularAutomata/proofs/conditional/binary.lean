import CellularAutomata.proofs.advice_theory.rev_is_rt_advice
import CellularAutomata.proofs.advice_theory.rt_eq_lt_iff_compress2_weak_rt_closed
import CellularAutomata.proofs.uniform_local.speedup
import Mathlib.Data.Fintype.Sum

/-!
# From binary collapse to a programmable reverse track

First lift ordinary reversal closure from Bool to every alphabet by expanding
and packing pairs. The padding theorem then gives `collapse_of_binary`.
Only after changing alphabets do we use the stronger, simultaneous access
to the input and its reversal needed by the fixed interpreter.
-/

namespace CellularAutomata.Separation

open CellAutomaton

/-- We only use nonempty prefixes, whose endpoints occur in a trace. -/
def ReverseTrack (α : Type) : Prop :=
  ∀ B : CA_rt (α × α), ∃ C : CA_rt α, ∀ w : Word α, 0 < w.length →
    C.accepts w = B.accepts (w ⨂ w.reverse)

def reverseAtN {α : Type} [Alphabet α] : (Advice.rev α).IsNTimeAdvice where
  C := (idCA (Option α)).composeKSteps Advice.rev_is_rt_advice.C 1
  spec w := by
    apply List.ext_getElem
    · show (Advice.rev α w).length = _
      simp
    · intro i hi _
      have size : i < w.length := by simpa using hi
      have rev := congrArg (fun ys : List α => ys[i]?) (Advice.rev_is_rt_advice.spec w)
      simp only [List.getElem?_eq_getElem hi, List.getElem?_map,
        List.getElem?_eq_getElem (show i < (List.range w.length).length by simpa using size),
        List.getElem_range, Option.map_some, Option.some.injEq] at rev
      simp only [List.getElem_map, List.getElem_range, composeKSteps_comp,
        show w.length ≥ 1 by omega, ite_true, idCA.comp_spec]
      exact rev

theorem reverse_of_collapse (α : Type) [Alphabet α]
    (collapse : ℒ (CA_rt α) = ℒ (CA_lt α)) : ReverseTrack α := by
  obtain ⟨closed⟩ := Advice.weak_rt_closed_of_isNTimeAdvice _ reverseAtN collapse
  intro B
  refine ⟨closed.map B, ?_⟩
  intro w _
  apply Bool.eq_iff_iff.mpr
  show w ∈ (closed.map B).L ↔ _
  rw [closed.spec]
  rfl

namespace Blocks

variable {α : Type}

def expand (w : Word (α × α)) := w.flatMap fun (a,b) => [a,b]

theorem length (w : Word (α × α)) : (expand w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (a.1 :: a.2 :: expand w).length = _
    simp [ih]; omega

private theorem lookup {β : Type} (v : Word β) (i : ℕ) : word_to_config v i = v[i]? := by
  by_cases h : i < v.length
  · rw [word_to_config_natcast_eq h, List.getElem?_eq_getElem h]
  · rw [word_to_config_apply, dif_neg (by omega), List.getElem?_eq_none (by omega)]

private theorem pair (w : Word (α × α)) (p : ℤ) :
    word_to_config (expand w) (2*p) = (word_to_config w p).map Prod.fst ∧
    word_to_config (expand w) (2*p+1) = (word_to_config w p).map Prod.snd := by
  by_cases positive : 0 ≤ p
  · lift p to ℕ using positive
    have get (v : Word (α × α)) (i : ℕ) :
        (expand v)[2*i]? = v[i]?.map Prod.fst ∧
        (expand v)[2*i+1]? = v[i]?.map Prod.snd := by
      induction v generalizing i with
      | nil => simp [expand]
      | cons a v ih =>
        cases i with
        | zero => exact ⟨rfl, rfl⟩
        | succ i =>
          rw [Nat.mul_succ]
          exact ih i
    rw [show (2:ℤ)*p = ↑(2*p) by omega, show (↑(2*p):ℤ)+1 = ↑(2*p+1) by omega,
      lookup, lookup, lookup]
    exact get w p
  · simp only [word_to_config_apply, dif_neg (by omega : ¬(0 ≤ 2*p ∧
        2*p < (expand w).length)), dif_neg (by omega : ¬(0 ≤ 2*p+1 ∧
        2*p+1 < (expand w).length)), dif_neg (by omega : ¬(0 ≤ p ∧ p < w.length))]
    exact ⟨rfl,rfl⟩

section

variable [Alphabet α]

/- The odd times hold simulated states. At even positive times each
intermediate site passes its two neighbors' states on to the next site. -/
private def slow (B : CA_rt (α × α)) : CA_rt α where
  Q := Option α ⊕ (B.Q ⊕ B.Q × B.Q × B.Q)
  alphabetQ := {}
  embed := Sum.inl
  project
    | .inr (.inl q) => B.project q
    | _ => false
  δ
    | _, .inl c, .inl r => .inr (.inl (B.embed (c.bind fun a => r.map fun b => (a,b))))
    | .inr (.inl l), .inr (.inl c), .inr (.inl r) => .inr (.inr (l,c,r))
    | .inr (.inr l), .inr (.inr c), .inr (.inr r) => .inr (.inl (B.δ l.1 c.2.1 r.2.2))
    | _, _, _ => .inl none

private theorem slow_run (B : CA_rt (α × α)) (w : Word (α × α)) (t : ℕ) :
    (∀ p, ∃ q, (slow B).nextt (expand w) (2*t+1) p = Sum.inr (.inl q)) ∧
    ∀ p, (slow B).nextt (expand w) (2*t+1) (2*p) =
      Sum.inr (.inl (B.nextt w t p)) := by
  induction t with
  | zero =>
    constructor
    · intro p
      rw [nextt_succ, next_apply]
      exact ⟨_,rfl⟩
    · intro p
      rw [nextt_succ, next_apply]
      change Sum.inr (α := Option α) (Sum.inl (β := B.Q × B.Q × B.Q)
        (B.embed ((word_to_config (expand w) (2*p)).bind fun a =>
          (word_to_config (expand w) (2*p+1)).map fun b => (a,b)))) = _
      rw [(pair w p).1, (pair w p).2]
      change _ = Sum.inr (α := Option α)
        (Sum.inl (β := B.Q × B.Q × B.Q) (B.embed (word_to_config w p)))
      cases word_to_config w p <;> rfl
  | succ t ih =>
    let state := fun p => (ih.1 p).choose
    have row (p) : (slow B).nextt (expand w) (2*t+1) p = Sum.inr (.inl (state p)) :=
      (ih.1 p).choose_spec
    have even (p) : state (2*p) = B.nextt w t p :=
      Sum.inl.inj (Sum.inr.inj ((row _).symm.trans (ih.2 p)))
    have update (p) : (slow B).nextt (expand w) (2*(t+1)+1) p =
        Sum.inr (.inl (B.δ (state (p-2)) (state p) (state (p+2)))) := by
      rw [show 2*(t+1)+1 = 2*t+1+1+1 by omega]
      rw [nextt_succ, next_apply, nextt_succ _ _ (2*t+1)]
      simp only [next_apply, row]
      rw [show p-1-1 = p-2 by omega, show p+1+1 = p+2 by omega]
      rfl
    constructor
    · exact fun p => ⟨_,update p⟩
    · intro p
      rw [update, show 2*p-2 = 2*(p-1) by omega, show 2*p+2 = 2*(p+1) by omega,
        even, even, even, nextt_succ B.toCellAutomaton, next_apply B.toCellAutomaton]

private theorem slow_accepts (B : CA_rt (α × α)) (w : Word (α × α)) (pos : 0 < w.length) :
    (slow B).accepts (expand w) = B.accepts w := by
  have h := (slow_run B w (w.length-1)).2 0
  rw [mul_zero, show 2*(w.length-1)+1 = (expand w).length-1 by rw [length]; omega] at h
  exact congrArg (slow B).project h

/-- The third component remembers the output *between* the two ticks. -/
private def fast (C : CA_rt α) : CellAutomaton (Option (α × α)) Bool where
  Q := C.Q × C.Q × Bool
  embed a := (C.embed (a.map Prod.fst), C.embed (a.map Prod.snd), false)
  project s := s.2.2
  δ l c r :=
    let first := C.δ l.2.1 c.1 c.2.1
    let second := C.δ c.1 c.2.1 r.1
    (C.δ (C.δ l.1 l.2.1 c.1) first second,
     C.δ first second (C.δ c.2.1 r.1 r.2.1), C.project first)

omit [Alphabet α] in
private theorem fast_run (C : CA_rt α) (w : Word (α × α)) (t : ℕ) (p : ℤ) :
    let here := (fast C).nextt w t p
    here.1 = C.nextt (expand w) (2*t) (2*p) ∧
    here.2.1 = C.nextt (expand w) (2*t) (2*p+1) ∧
    (0 < t → here.2.2 = C.comp (expand w) (2*t-1) (2*p)) := by
  induction t generalizing p with
  | zero =>
    exact ⟨congrArg C.embed (pair w p).1.symm, congrArg C.embed (pair w p).2.symm, by omega⟩
  | succ t ih =>
    rw [nextt_succ, next_apply, show 2*(t+1) = 2*t+1+1 by omega, Nat.add_sub_cancel]
    simp only [comp_apply, nextt_succ, next_apply]
    dsimp only [fast] at *
    rw [(ih (p-1)).1, (ih (p-1)).2.1, (ih p).1, (ih p).2.1,
      (ih (p+1)).1, (ih (p+1)).2.1]
    simp only [show 2*(p-1) = 2*p-1-1 by omega, show 2*(p+1) = 2*p+1+1 by omega,
      sub_add_cancel, add_sub_cancel_right]
    exact ⟨trivial, trivial, fun _ => trivial⟩

theorem pack (C : CA_rt α) :
    ∃ D : CA_rt (α × α), ∀ w : Word (α × α), 0 < w.length →
      D.accepts w = C.accepts (expand w) := by
  refine ⟨toRtCa ((UniformLocal.saveOne _ _).compile (fast C)), ?_⟩
  intro w pos
  change ((UniformLocal.saveOne _ _).compile (fast C)).trace w (w.length-1) =
    C.trace (expand w) ((expand w).length-1)
  rw [UniformLocal.saveOne_trace _ _ _ (by omega), Nat.sub_add_cancel pos, length]
  simpa only [mul_zero] using! (fast_run C w w.length 0).2.2 pos

end

private theorem reverse_expand (w : Word (α × α)) :
    (expand w).reverse = expand (w.reverse.map Prod.swap) := by
  rw [expand, expand, List.reverse_flatMap, List.flatMap_map]
  rfl

theorem reversed_pair (w : Word (α × α)) (p : ℤ) :
    word_to_config (expand w).reverse (2*p) = (word_to_config w.reverse p).map Prod.snd ∧
    word_to_config (expand w).reverse (2*p+1) = (word_to_config w.reverse p).map Prod.fst := by
  have swapped : word_to_config (w.reverse.map Prod.swap) p =
      (word_to_config w.reverse p).map Prod.swap := by
    simp [word_to_config_apply]
  rw [reverse_expand, (pair _ _).1, (pair _ _).2, swapped, Option.map_map, Option.map_map]
  exact ⟨rfl, rfl⟩

private theorem relabel {β : Type} (C : CA_rt α) (f : β → α) (w : Word β) :
    (C.map_embed f).accepts w = C.accepts (w.map f) :=
  Bool.eq_iff_iff.mpr (map_embed_L C f w)

private theorem large {P : Type → Prop} (h : P Bool)
    (step : ∀ {β} [Alphabet β], P β → P (β × β)) (n : ℕ) :
    ∃ (β : Type) (_ : Alphabet β), n+2 ≤ Fintype.card β ∧ P β := by
  induction n with
  | zero => exact ⟨Bool, inferInstance, by simp, h⟩
  | succ n ih =>
    obtain ⟨β, inst, size, rev⟩ := ih
    refine ⟨β × β, inferInstance, ?_, step rev⟩
    rw [Fintype.card_prod]
    nlinarith

private theorem coding {P : Type → Prop} (h : P Bool)
    (step : ∀ {β} [Alphabet β], P β → P (β × β)) (α : Type) [Alphabet α] :
    ∃ (β : Type) (encode : α → β) (decode : β → α), P β ∧ Function.LeftInverse decode encode := by
  obtain ⟨β, inst, size, rev⟩ := large h step (Fintype.card α)
  obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card β by omega)
  exact ⟨β, encode, Function.invFun encode, rev, Function.leftInverse_invFun encode.injective⟩

def Backwards (B : CA_rt α) : Prop :=
  ∃ C : CA_rt α, ∀ w : Word α, 0 < w.length → C.accepts w = B.accepts w.reverse

theorem backwards_of_rev [Alphabet α] {B : CA_rt α}
    (h : Language.rev B.L ∈ ℒ (CA_rt α)) : Backwards B := by
  obtain ⟨C, eq⟩ := h
  exact ⟨C, fun w _ => Bool.eq_iff_iff.mpr (Set.ext_iff.mp eq.symm w)⟩

theorem backwards_of_embedding {β : Type} {encode : α → β} {decode : β → α} {B : CA_rt α}
    (inverse : Function.LeftInverse decode encode) (h : Backwards (B.map_embed decode)) :
    Backwards B := by
  obtain ⟨C, spec⟩ := h
  refine ⟨C.map_embed encode, ?_⟩
  intro w pos
  rw [relabel, spec _ (by simpa using pos), relabel, ← List.map_reverse, List.map_map,
    inverse.id, List.map_id]

private def Reverses (α : Type) := ∀ B : CA_rt α, Backwards B

private theorem double_reversal [Alphabet α] (h : Reverses α) : Reverses (α × α) := by
  intro B
  obtain ⟨C, spec⟩ := h (slow (B.map_embed Prod.swap))
  obtain ⟨D, packed⟩ := pack C
  refine ⟨D, ?_⟩
  intro w pos
  calc
    D.accepts w = C.accepts (expand w) := packed w pos
    _ = (slow (B.map_embed Prod.swap)).accepts (expand (w.reverse.map Prod.swap)) := by
      rw [spec _ (by rw [length]; omega), reverse_expand]
    _ = (B.map_embed Prod.swap).accepts (w.reverse.map Prod.swap) :=
      slow_accepts _ _ (by simpa using pos)
    _ = B.accepts w.reverse := by simp [relabel, List.map_map]

/-- Ordinary binary reversal closure already suffices for the padding
argument over every alphabet. No access to both tracks is needed here. -/
theorem collapse_of_reversal
    (h : ℒ_rev (CA_rt Bool) ⊆ ℒ (CA_rt Bool)) (α : Type) [Alphabet α] :
    ℒ (CA_rt α) = ℒ (CA_lt α) := by
  have bits : Reverses Bool := by
    intro B
    exact backwards_of_rev (h ⟨B.L, ⟨B, rfl⟩, rfl⟩)
  rw [← ca_2n_eq_ca_lt]
  apply rt_eq_rt_rev_implies_rt_eq_2n
  intro γ inst
  obtain ⟨β, encode, decode, rev, inverse⟩ := coding bits double_reversal γ
  rintro _ ⟨_, ⟨B, rfl⟩, rfl⟩
  obtain ⟨C, spec⟩ := backwards_of_embedding inverse (rev (B.map_embed decode))
  refine ⟨fix_empty (B.accepts []) C, ?_⟩
  ext w
  show w.reverse ∈ B.L ↔ w ∈ (fix_empty (B.accepts []) C).L
  rw [fix_empty_spec]
  by_cases empty : w = []
  · subst w
    show B.accepts [] = true ↔ _
    simp
  · simp only [beq_iff_eq, empty, ite_false, decide_eq_true_eq]
    show B.accepts w.reverse = true ↔ C.accepts w = true
    rw [spec _ (List.length_pos_of_ne_nil empty)]

end Blocks

theorem binary_iff_reversal :
    ℒ (CA_rt Bool) = ℒ (CA_lt Bool) ↔ ℒ_rev (CA_rt Bool) ⊆ ℒ (CA_rt Bool) := by
  constructor
  · intro collapse
    rw [collapse, ← ca_2n_eq_ca_lt]
    exact ca_rt_rev_subset_ca_2n
  · exact fun h => Blocks.collapse_of_reversal h Bool

/-- Binary collapse gives equality over every finite nonempty alphabet. -/
theorem collapse_of_binary (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (α : Type) [Alphabet α] : ℒ (CA_rt α) = ℒ (CA_lt α) :=
  Blocks.collapse_of_reversal (binary_iff_reversal.mp collapse) α

/-- The interpreter can now read both tracks over its own token alphabet. -/
theorem Blocks.reverse_of_binary (α : Type) [Alphabet α]
    (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) : ReverseTrack α :=
  reverse_of_collapse α (collapse_of_binary collapse α)

end CellularAutomata.Separation
