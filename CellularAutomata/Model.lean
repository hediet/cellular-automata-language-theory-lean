import CslibFrontier.Computability.Automata.Cellular
import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Complexity.FineGrained.WeakExponentialTimeHypothesis
import CslibFrontier.Computability.Complexity.Problems.TQBF
import CslibFrontier.Logics.Propositional.QBF.QResolution

/-! Definitions for the independent statements. This module imports no proof in this project. -/

namespace CellularAutomata.Publication
open Cslib Cslib.Automata.CA Cslib.Complexity Cslib.Circuits Turing.MultiTapeTM

variable {α β : Type}

/-- The origin emits one letter at each tick `0, …, n-1`. There is no
quiescence restriction and input letters need not have distinct states. -/
def Transductions (α β : Type) : Set (List α → List β) :=
  {f | ∃ (Q : Type) (_ : Finite Q) (init : Option α → Q)
      (rule : Q → Q → Q → Q) (read : Q → β), ∀ w : List α,
    let row := fun i : ℤ => init (if h : i ≥ 0 ∧ i < w.length then some w[i.toNat] else none)
    let step := fun (r : ℤ → Q) (i : ℤ) => rule (r (i-1)) (r i) (r (i+1))
    f w = (List.range w.length).map fun t => read (step^[t] row 0)}

/-- Fixed-alphabet elimination. The consumer sees both the word and its annotation. -/
def WeaklyRTClosed (f : List α → List β) : Prop :=
  (∀ w, (f w).length = w.length) ∧
    ∀ L ∈ realTime (α × β), {w | w.zip (f w) ∈ L} ∈ realTime α

/-- Elimination still works when the input carries extra finite tracks. -/
def RTClosed (f : List α → List β) : Prop :=
  ∀ (γ : Type) [Finite γ] [Nonempty γ] (π : γ → α), WeaklyRTClosed (f ∘ List.map π)

/-- Pack consecutive pairs at the left. The remainder of the track is blank. -/
def compress₂ (w : List α) :=
  (List.range w.length).map fun i => (w[2*i]?, w[2*i+1]?)

/-- One-based position `⌊n/2⌋`, so no mark on a word of length zero or one. -/
def middle (w : List Unit) :=
  (List.range w.length).map fun i => some (i+1) == some (w.length / 2)

def logMarker (w : List α) :=
  (List.range w.length).map fun i => some (i+1) == some (Nat.log 2 w.length)

/-- Record membership for every nonempty prefix in increasing order. -/
noncomputable def prefixDecisions (A : Language α) (w : List α) : List Bool := by
  classical
  exact (List.range w.length).map fun i => decide (w.take (i+1) ∈ A)

namespace Projection

abbrev Byte := ((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × Bool))

def expand (w : List (α × α)) := w.flatMap fun (a,b) => [a,b]

/-- A finite concatenation of constants and powers, all with the same exponent. -/
inductive Header : (ℕ → List Byte) → Prop
  | literal (u : List Byte) : Header (fun _ => u)
  | power (u : List Byte) : Header (fun r => (List.replicate r ()).flatMap fun _ => u)
  | append {P R} : Header P → Header R → Header (fun r => P r ++ R r)

/-- One byte per bit in order, then a fixed footer. Only the header depends on A. -/
def Reduces (A B : Language Bool) : Prop :=
  ∃ P, Header P ∧ ∀ r (w : List Bool), w.length ≤ r →
    let byte := fun a b => (((false,false),(false,false)),((false,false),(a,b)))
    let tape := P r ++ w.map (byte false) ++ [byte true false]
    (expand (expand (expand tape)) ∈ B ↔ w ∈ A)

end Projection

namespace Prenex
open Cslib.Logic.PL

/-- Bit `i` binds variable `i` (true = existential), innermost first.
No restrictions on alternation, clause width or unused binders. -/
abbrev Formula := {p : List Bool × CNF ℕ // ∀ i ∈ p.2.vars, i < p.1.length}

def encoding : Formula ↪ List Bool where
  toFun φ := encProd (encList encBool) encCNF φ.val
  inj' _ _ eq := Subtype.ext ((encProd (encList encBool) encCNF).injective eq)

def language : Set Formula :=
  {φ | let qs := φ.val.1.zipIdx.reverse.map fun p => (p.1, [p.2])
       (QBF.PCNF.mk qs φ.val.2).toQBF ∈ TQBF}

def binders (φ : Formula) := φ.val.1.length

end Prenex

def QBFHardness : Prop :=
  ¬DecidableInPowerExpTime Prenex.language Prenex.encoding Prenex.binders (1/2)

namespace Orbit

abbrev Instance := Σ s, Circuit Boolean.signature s s × (Fin s → Bool) × (Fin s → Bool)

def encoding : Instance ↪ List Bool where
  toFun p := encProd (encProd encUnary Boolean.encCode) (encProd encBits encBits)
    ((p.1, p.2.1.code), List.ofFn p.2.2.1, List.ofFn p.2.2.2)
  inj' := by
    rintro ⟨s, f, x, y⟩ ⟨t, g, a, b⟩ eq
    obtain ⟨data, ends⟩ := Prod.ext_iff.mp
      ((encProd (encProd encUnary Boolean.encCode) (encProd encBits encBits)).injective eq)
    obtain ⟨rfl, gates⟩ := Prod.ext_iff.mp data
    obtain rfl := Circuit.code_injective gates
    obtain ⟨start, finish⟩ := Prod.ext_iff.mp ends
    obtain rfl := List.ofFn_injective start
    obtain rfl := List.ofFn_injective finish
    rfl

def language : Set Instance :=
  {p | ∃ j : ℕ, (p.2.1.eval Boolean.interpretation)^[j] p.2.2.1 = p.2.2.2}

end Orbit

/-- Exact bit width of a polynomial-time-generated successor system.
Not an asymptotic bound on a machine's visited work-tape cells. -/
def ConfigurationSpace (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ g : α → Orbit.Instance, ComputableInPolyTime g enc Orbit.encoding ∧
    (∀ x, (g x).1 ≤ s (enc x).length) ∧
    (∀ x, x ∈ A ↔ g x ∈ Orbit.language)}

end CellularAutomata.Publication
