import CellularAutomata.proofs.advice_theory.fuel.effective
import CellularAutomata.proofs.advice_theory.finite_rt_disclosure

/-!
# Effective access to an entire advice word

Strong closure gives one RT checker for the graph on candidate-decorated
inputs. Enumerate just those decorations, not the abstract CA states or
any implementation of the closure operation.
-/

namespace CellularAutomata

namespace Fuel

variable {α Γ : Type} (letters : List Γ)

private def extend (a : α) (xs : List (Word (α × Γ))) :=
  letters.flatMap fun b => xs.map ((a,b) :: ·)

private def candidates (w : Word α) : List (Word (α × Γ)) :=
  w.foldr (extend letters) [[]]

private theorem candidate_iff (all : ∀ b, b ∈ letters) (w : Word α) (u : Word (α × Γ)) :
    u ∈ candidates letters w ↔ u.map Prod.fst = w := by
  induction w generalizing u with
  | nil => simp [candidates]
  | cons a w ih =>
    change u ∈ extend letters a (candidates letters w) ↔ _
    cases u with
    | nil => simp [extend]
    | cons x u =>
      rcases x with ⟨a',b⟩
      simp [extend,all,ih,eq_comm,and_comm]

variable [Primcodable α] [Primcodable Γ]

private theorem candidates_primrec : Primrec (candidates (α := α) letters) := by
  apply Primrec.list_foldr .id (.const [[]]) (h := fun _ p => extend letters p.1 p.2)
  unfold Primrec₂ extend
  apply Primrec.list_flatMap (.const _)
  unfold Primrec₂
  apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp .fst))
  unfold Primrec₂
  exact Primrec.list_cons.comp
    ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp .fst))).pair (Primrec.snd.comp .fst)) .snd

def binaryWords (n : ℕ) : List (Word Bool) :=
  (candidates [false,true] (List.replicate n false)).map (List.map Prod.snd)

theorem binaryWords_primrec : Primrec binaryWords :=
  Primrec.list_map ((candidates_primrec _).comp zeros_primrec)
    (Primrec.list_map Primrec.snd (Primrec.snd.comp .snd).to₂).to₂

@[simp] theorem mem_binaryWords (w : Word Bool) (n : ℕ) :
    w ∈ binaryWords n ↔ w.length = n := by
  have all : ∀ b, b ∈ [false,true] := by decide
  rw [binaryWords,List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    have len := congrArg List.length ((candidate_iff _ all _ _).mp hu)
    simpa using len
  · intro len
    refine ⟨List.replicate n false ⨂ w,(candidate_iff _ all _ _).mpr ?_,?_⟩
    · exact List.map_fst_zip (by simp [len])
    · exact List.map_snd_zip (by simp [len])

end Fuel

open Fuel

/-- A single lift suffices for primitive recursive evaluation of the full
word. This is not a linear-time spatial simulation. -/
theorem Advice.primrec_of_graph {α Γ : Type} [Alphabet α] [Alphabet Γ]
    [Primcodable α] [Primcodable Γ] (A : Advice α Γ)
    (C : CA_rt (α × Γ)) (spec : C.L = A.graph_language) : Primrec A.f := by
  obtain ⟨letters,_,all⟩ := Finite.exists_univ_list Γ
  let index := fun w : Word α => (candidates letters w).findIdx C.accepts
  have search : Primrec index :=
    Primrec.list_findIdx (candidates_primrec letters) (C.primrec_accepts.comp Primrec.snd).to₂
  have pick := (Primrec.list_getD ([] : Word (α × Γ))).comp (candidates_primrec letters) search
  have read : Primrec fun w => ((candidates letters w).getD (index w) []).map Prod.snd :=
    Primrec.list_map pick (Primrec.snd.comp .snd).to₂
  apply read.of_eq
  intro w
  have found (u : Word (α × Γ)) : C.accepts u ↔ u.map Prod.snd = A (u.map Prod.fst) := by
    change u ∈ C.L ↔ _
    rw [spec]
    rfl
  have hi : index w < (candidates letters w).length := by
    apply List.findIdx_lt_length_of_exists
    refine ⟨w ⨂ A w,(candidate_iff _ all _ _).mpr ?_,(found _).mpr ?_⟩
    · exact List.map_fst_zip (by simp)
    · simp [List.map_fst_zip (show w.length ≤ (A w).length by simp),
        List.map_snd_zip (show (A w).length ≤ w.length by simp)]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
    (found _).mp (List.findIdx_getElem (w := hi)),(candidate_iff _ all _ _).mp (List.getElem_mem hi)]

theorem Advice.primrec_of_rt_closed {α Γ : Type} [Alphabet α] [Alphabet Γ]
    [Primcodable α] [Primcodable Γ] (A : Advice α Γ) (cl : A.rt_closed) : Primrec A.f :=
  A.primrec_of_graph (A.graphCa cl) (A.graphCa_spec cl)

end CellularAutomata
