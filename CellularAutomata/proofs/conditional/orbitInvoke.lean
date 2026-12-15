import CellularAutomata.proofs.conditional.orbitScan

/-! A bit program need only work on the image of the intended state
encoding. Its behavior on other queries still defines a total function,
so guessing arbitrary intermediate high words is sound. -/

namespace CellularAutomata.Separation.Orbit.Power
open Cslib Turing.MultiTapeTM Registers
noncomputable section

variable {h l : ℕ}

def pack (h l : ℕ) (xs : List Bool) : State h l :=
  (Fin.appendEquiv h l).symm (BitString.ofList (h+l) xs)

theorem pack_spec {xs : List Bool} (len : xs.length = h+l) :
    List.ofFn (bits (pack h l xs)) = xs := by
  change List.ofFn (Fin.appendEquiv h l ((Fin.appendEquiv h l).symm _)) = _
  rw [Equiv.apply_symm_apply, BitString.ofFn_ofList len]

def behavior (child : Code) (params : List Bool) (x : State h l) : State h l :=
  (Fin.appendEquiv h l).symm (fun j => eval child (request x j params))

theorem behavior_spec (child : Code) (params : List Bool) (x : State h l) (j : Fin (h+l)) :
    eval child (request x j params) = bits (behavior child params x) j := by
  exact (congrFun ((Fin.appendEquiv h l).apply_symm_apply
    (fun j => eval child (request x j params))) j).symm

theorem encoded_power (C : CA_rt Token) (ordered : Query.Ordered C) (search : Search C)
    (n d : ℕ) {X : Type} (f : X → X) (write : X → State h l)
    (params : List Bool) (child : Code)
    (correct : ∀ x j, eval child (request (write x) j params) = bits (write (f x)) j)
    (x : X) (j : Fin (h+l)) :
    eval ((layer C n h l params.length)^[d] child) (request (write x) j params) =
      bits (write (f^[(n+1)^d] x)) j := by
  have comm : Function.Semiconj write f (behavior child params) := by
    intro z
    apply (Fin.appendEquiv h l).injective
    funext i
    exact (correct z i).symm.trans (behavior_spec child params _ _)
  rw [layers_spec C ordered search n d (behavior child params) params child
    (behavior_spec child params), ← comm.iterate_right _ x]

def swapParts (a : ℕ × ℕ) (xs : List Bool) :=
  let after := xs.drop a.1
  after.take a.1 ++ (xs.take a.1 ++ after.drop a.1)

def swapCode : Registers.Routine (encProd encUnary encUnary)
    (fun (p,r) => p+(p+r)) (fun (p,r) => p+(p+r)) swapParts :=
  Classical.choice (build (by polytime) (by polytime) (by unfold swapParts; polytime))

def swap (p r : ℕ) : Code := openInput :: (swapCode.code (p,r) ++ closeInput (p+(p+r)))

theorem swap_spec (a b params tail : List Bool) (len : a.length = b.length) :
    run (swap a.length params.length) (start (a ++ (b ++ params) ++ tail)) =
      start (b ++ (a ++ params)) := by
  have eq : swapParts (a.length,params.length) (a ++ (b ++ params)) = b ++ (a ++ params) := by
    simp only [swapParts, List.drop_left, List.take_left]
    rw [len, List.take_left, List.drop_left]
  have result := swapCode.spec (a.length,params.length) _ tail _
    (by simp [len]) (by rw [eq]; simp [len]) (open_spec (a ++ (b ++ params) ++ tail))
  rw [eq] at result
  have done := close_spec result
  rw [List.length_append, List.length_append, ← len] at done
  rw [swap, run_cons, run_append]
  exact done

def selectors (p : ℕ) := List.ofFn fun j : Fin p => unaryField p j.val

def invoke (C : CA_rt Token) (p r extra : ℕ) (child : Code) :=
  closeInput (p+r+extra) ++
    Prenex.vector C (p+r+extra) p (swap p r ++ child) (selectors p)

/-- Use one more ordered evaluation to collect all bits of a powered
state. Preserve a caller suffix without passing it to the child. -/
theorem invoke_spec (C : CA_rt Token) (ordered : Query.Ordered C) (child : Code)
    (params extra : List Bool) (x y : State h l) (row : Row)
    (correct : ∀ j, eval child (request x j params) = bits y j)
    (input : Frame row (List.ofFn (bits x) ++ params ++ extra)) :
    Frame (run (invoke C (h+l) params.length extra.length child) row)
      (List.ofFn (bits y) ++ false :: (List.ofFn (bits x) ++ params ++ extra)) := by
  let common := List.ofFn (bits x) ++ params ++ extra
  have width : common.length = h+l+params.length+extra.length := by simp [common, Nat.add_assoc]
  have startRow : run (closeInput common.length) row = start common :=
    close_spec (tail := []) (by rw [List.append_nil]; exact input)
  have valid : ∀ w ∈ selectors (h+l), w.length = h+l := by
    intro w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact unary_length j.isLt.le
  have query (j : Fin (h+l)) :
      eval (swap (h+l) params.length ++ child) (unaryField (h+l) j.val ++ common) = bits y j := by
    have eq := swap_spec (unaryField (h+l) j.val) (List.ofFn (bits x)) params extra
      (by rw [unary_length j.isLt.le, List.length_ofFn])
    rw [unary_length j.isLt.le, List.append_assoc _ _ extra] at eq
    rw [eval, run_append, eq]
    exact correct j
  obtain ⟨store,pin⟩ := Prenex.vector_spec C ordered (h+l) (swap (h+l) params.length ++ child)
    common _ valid
  simp only [selectors, List.map_ofFn, Function.comp_def, query] at store
  rw [invoke, run_append, ← width, startRow]
  exact ⟨pin, store⟩

end
end CellularAutomata.Separation.Orbit.Power
