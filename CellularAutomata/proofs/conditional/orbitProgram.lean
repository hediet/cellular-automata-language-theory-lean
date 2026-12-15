import CellularAutomata.proofs.conditional.orbitCoarse
import CellularAutomata.proofs.conditional.orbitSeeds

/-! The complete instruction stream for circuit reachability. All
choices at run time are made by the two interfaces of one evaluator.
In particular the program constructor does not take a good cover. -/

namespace CellularAutomata.Separation.Orbit
open Cslib Turing.MultiTapeTM Clock Landmarks Registers
noncomputable section

private def prepare (a : ℕ × ℕ) (data : List Bool) :=
  (true :: List.replicate (a.1-1) false) ++ (List.replicate a.1 false ++ data)

def prepareCode : Registers.Routine (encProd encUnary encUnary) Prod.snd
    (fun (p,g) => p+(p+g)) prepare :=
  Classical.choice (build (by polytime) (by polytime) (by unfold prepare; polytime))

def decideTag (p g : ℕ) (child : Code) :=
  openInput :: (prepareCode.code (p,g) ++ closeInput (p+(p+g)) ++ child ++
    [localOp fun c => { c with answer := !c.answer }])

private theorem decideTag_spec {u b : ℕ} (data : List Bool) (child : Code) (z : Label (2^u) b)
    (correct : ∀ j, eval child (Power.request (Coarse.encode (u := u) (b := b) (some none)) j data)
      = Power.bits (Coarse.encode z) j) :
    eval (decideTag (u+b+2) data.length child) data = true ↔ z = none := by
  let j : Fin (0+(u+b+2)) := ⟨0, by omega⟩
  let args := (u+b+2,data.length)
  have len : (prepare args data).length = (u+b+2)+((u+b+2)+data.length) := by
    simp [prepare, args]; omega
  have setup := prepareCode.spec args data [] _ rfl len
    (by rw [List.append_nil]; exact open_spec data)
  have close := close_spec setup
  have request : prepare args data =
      Power.request (Coarse.encode (u := u) (b := b) (some none)) j data := by
    rw [Power.request, Coarse.encode_spec, label_start]
    simp [Power.unaryField, j, prepare, args]
  rw [len, request] at close
  have bit : Power.bits (Coarse.encode z) j = false ↔ z = none := by
    rw [← List.getD_ofFn (Power.bits (Coarse.encode z)) j false, Coarse.encode_spec]
    rcases z with _ | (_ | ⟨i,low⟩) <;>
      simp [j, label_accept, label_start, label_point, List.replicate_succ]
  rw [eval, decideTag, run_cons, run_append, run_append, run_append, close, run_cons, run_nil,
    local_tick, Bool.not_eq_true']
  exact (congrArg (· = false) (correct j)).to_iff.trans bit

variable (C : CA_rt Token)

def power (fanIn depth h l g : ℕ) (child : Code) :=
  (Power.layer C (fanIn-1) h l g)^[depth] child

private theorem power_spec (ordered : Query.Ordered C) (search : Search C)
    {h l fanIn : ℕ} (positive : 0 < fanIn) (depth : ℕ) {X : Type} (f : X → X)
    (write : X → Power.State h l) (data : List Bool) (child : Code)
    (correct : ∀ x j, eval child (Power.request (write x) j data) = Power.bits (write (f x)) j)
    (x : X) (j : Fin (h+l)) :
    eval (power C fanIn depth h l data.length child) (Power.request (write x) j data) =
      Power.bits (write (f^[fanIn^depth] x)) j := by
  have out := Power.encoded_power C ordered search (fanIn-1) depth f write data child correct x j
  rwa [Nat.sub_add_cancel positive] at out

def seededProgram (k : ℕ) (p : Instance) (g : ℕ) : Code :=
  let m := block k p.1
  let u := D k
  let r := raw k * m
  let v := fine k * m
  let a := outerHigh k p.1
  let b := coarse k * m
  let cut := graphs k * seedWidth r v
  let base := Raw.program u (2^m * 2^r) ((r,v,g),p)
  let walk := Fine.program u a b g cut base
  let inner := power C (fan k) (depth k*m) (v-r) (r+u+3) g walk
  let jump := Coarse.program C u a b g cut inner
  decideTag (u+b+2) g (power C (2^m) u 0 (u+b+2) g jump)

theorem seeded_spec (ordered : Query.Ordered C) (search : Search C)
    (k : ℕ) (p : Instance) (data : List Bool) :
    eval (seededProgram C k p data.length) data = true ↔ withSeeds k p data := by
  let m := block k p.1
  let r := raw k * m
  let v := fine k * m
  let a := outerHigh k p.1
  let b := coarse k * m
  let cut := graphs k * seedWidth r v
  have room : b ≤ v := Nat.mul_le_mul_right _ (by rw [fine_eq]; omega)
  have fit : p.1 ≤ r+v := by
    rw [show r+v = D k * m by unfold r v D; ring]
    exact Clock.pad k _
  have eq : D k+v+2 = a+b := (outer_split k p.1).symm
  have width : D k+v+3 = v-r+(r+D k+3) := by
    have small : r ≤ b := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    omega
  let inner := jump (Raw.split fit) (bank (R := graphs k) r v data)
    (p.2.1.eval Circuits.Boolean.interpretation) p.2.2.1 p.2.2.2 (2^m * 2^r)
  have walk := Fine.program_spec eq data cut inner width _
    (Raw.program_spec fit data p.2.1 p.2.2.1 p.2.2.2 (2^m * 2^r))
  have raised := power_spec C ordered search (fan_pos k).le (depth k*m) _ _ data _ walk
  have coarseStep := Coarse.program_spec eq data cut inner (fan k ^ (depth k*m)) C ordered
    width room _ raised
  have full := power_spec C ordered search (Nat.two_pow_pos m) (D k) _ _ data _ coarseStep
  exact decideTag_spec data _ _ (full (some none))

def program (k : ℕ) (p : Instance) :=
  eliminate C (block k p.1) (blockCount k)
    (seededProgram C k p (blockCount k * block k p.1))

theorem program_test (ordered : Query.Ordered C) (search : Search C) (k : ℕ) (p : Instance) :
    test k p ↔ eval (program C k p) [] = true := by
  apply close_seeds C search
  intro data len
  rw [← len]
  exact seeded_spec C ordered search k p data

theorem program_spec (ordered : Query.Ordered C) (search : Search C)
    (k : ℕ) (hk : 1 ≤ k) (p : Instance) :
    p ∈ language ↔ eval (program C k p) [] = true :=
  (test_spec k hk p).trans (program_test C ordered search k p)

end
end CellularAutomata.Separation.Orbit
