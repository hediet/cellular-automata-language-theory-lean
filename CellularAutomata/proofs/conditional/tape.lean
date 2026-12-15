import CellularAutomata.proofs.conditional.cost
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Word operations on Frontier's deterministic multitape machines

Each instruction is a letter of a fixed finite type, not a function supplied
by an oracle. A fold dispatches on this letter and charges every intermediate
row in the actual bit encoding.
-/

namespace CellularAutomata.Separation.Tape

open Turing.MultiTapeTM

variable {α β γ : Type}

theorem flatMap {source : α ↪ List Bool} {target : β ↪ List Bool} {f : α → List β}
    (hf : ComputableInPolyTime f source (encList target)) :
    ComputableInPolyTime (List.flatMap f) (encList source) (encList target) := by
  refine ((ComputableInPolyTime.flatten target).comp hf.map).of_enc_eq ?_
  intro w
  rw [List.flatMap_def]
  rfl

variable [Finite α] [Finite β]

theorem zipWith [Finite γ] (f : α → β → γ) :
    ComputableInPolyTime (fun p : List α × List β => List.zipWith f p.1 p.2)
      (encProd (wordEnc α) (wordEnc β)) (wordEnc γ) := by
  have table : ComputableInPolyTime (fun z : α × β => f z.1 z.2)
      (encProd (encFinite α) (encFinite β)) (encFinite γ) := .of_finite _
  refine (table.map.comp (.zip _ _)).of_enc_eq ?_
  intro p
  simp only [Function.comp_apply, List.zip_eq_zipWith, List.map_zipWith]

theorem word_length_le (w : List α) {n : ℕ} (hw : w.length ≤ n) :
    (wordEnc α w).length ≤ n * (2 * Nat.card α + 1) :=
  (length_encList_le (encFinite α) w (fun a _ => (length_encFinite_lt a).le)).trans
    (Nat.mul_le_mul_right _ hw)

theorem fold (f : List α → β → List α)
    (body : ∀ a, ComputableInPolyTime (fun w => f w a) (wordEnc α) (wordEnc α))
    (small : ∀ w a, (f w a).length ≤ w.length) :
    ComputableInPolyTime (fun x : List α × List β => x.2.foldl f x.1)
      (encProd (wordEnc α) (wordEnc β)) (wordEnc α) := by
  have step : ComputableInPolyTime (fun p : List α × β => f p.1 p.2)
      (encProd (wordEnc α) (encFinite β)) (wordEnc α) :=
    .finite_cases (branch := fun a (p : List α × β) => f p.1 a)
      (.snd (wordEnc α) (encFinite β))
      (fun a => (body a).comp (.fst (wordEnc α) (encFinite β)))
  have size : PolyBounded (fun x => (encProd (wordEnc α) (wordEnc β) x).length)
      (fun x => x.1.length) :=
    (ComputableInPolyTime.fst (wordEnc α) (wordEnc β)).polyBounded_length.mono
      fun x => length_le_length_encList _ x.1
  refine .foldl' (step := f) (encA := encFinite β) (.snd _ _) (.fst _ _) step
    (size.mul (.const (2 * Nat.card α + 1))) ?_
  intro x i _
  apply word_length_le
  suffices ∀ (letters : List β) (row : List α), (letters.foldl f row).length ≤ row.length from
    this _ _
  intro letters
  induction letters with
  | nil => exact fun _ => le_rfl
  | cons a rest ih =>
    intro row
    show (rest.foldl f (f row a)).length ≤ row.length
    exact (ih _).trans (small row a)

end CellularAutomata.Separation.Tape
