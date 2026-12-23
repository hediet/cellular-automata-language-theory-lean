import CellularAutomata.proofs.advice_theory.chunks.fans
import CellularAutomata.proofs.advice_theory.chunks.match_parallel
import CellularAutomata.proofs.advice_theory.chunks.match_receiver

/-!
# Matching high keys in parallel

Keep a separate interval for each low branch, with the accepted source
words followed by every high key in fan order. Space is summed over the
intervals. Only the largest quadratic receiver time has to fit the clock.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {X β : Type} {J : ℕ → List X} {G L : X → ℕ} {src : X → List (Word Bool × Word β)}
    {C D : ℕ}

namespace Matching

private theorem clock {s : List (Entry β)} {g l : ℕ}
    (size : ∀ e ∈ s, e.1.length = g ∧ e.2.length = l)
    (pos : 0 < l) (le : g ≤ l) (count : s.length ≤ C*2^g) :
    let t := layout s l (Fan.names g)
    (2*t.length+1)*t.length ≤ 3*(2*C+3)^2*(2^g*l)^2 := by
  intro t
  have bound : t.length ≤ (2*C+3)*(2^g*l) := by
    unfold t
    rw [length size _ (fun _ h => Fan.mem.mp h),Fan.length]
    calc
      _ ≤ C*2^g*(2*l) + 2^g*(3*l) :=
        Nat.add_le_add (Nat.mul_le_mul count (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have ticks (n : ℕ) : (2*n+1)*n ≤ 3*n^2 := by cases n <;> nlinarith
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact (ticks _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

variable [Alphabet β]

set_option synthInstance.maxSize 2048 in
private theorem printSources
    (h : Frames J fun x => (src x).flatMap (enclose ∘ payload)) :
    Frames J fun x => sources (src x) := by
  have count : Meter J fun x => (src x).length := by
    refine (h.filterMap fun a => if a.isSome then none else some ()).congr fun x => ?_
    simp [List.filterMap_flatMap,enclose,List.filterMap_map,Function.comp_def,
      ← List.map_eq_flatMap,List.map_const']
  have inner : Frames (rows J src) payload := Frames.split h
  have one := inner.length.const 1
  have tokens : Frames (rows J src) fun e => Receiver.tokens (payload e) := by
    refine (((inner.take one).map (true,·)).append ((inner.drop one).map (false,·))).congr ?_
    intro e
    cases payload e <;> rfl
  refine ((tokens.join count).map fun t => (some t,none)).congr fun x => ?_
  rw [sources,List.flatMap_map]

set_option synthInstance.maxSize 2048 in
private theorem printLayout
    (source : Frames J fun x => (src x).flatMap (enclose ∘ payload))
    (bits : Meter J G) (width : Meter J L) (power : Meter J fun x => 2^G x)
    (le : ∀ x, G x ≤ L x) (space : Fits J fun x => 2^G x*L x) :
    Frames J fun x => layout (src x) (L x) (Fan.names (G x)) := by
  let _ : Inhabited (Slot β) := ⟨.inr none⟩
  have names := bits.branch_names power (space.mono fun x => Nat.mul_le_mul_left _ (le x))
  have data := (width.onBranches power space).fill (Sum.inr none : Slot β)
  have sites : Frames (rows J (branches G)) fun i =>
      cells (β := β) i.2 (List.replicate (L i.1) none) :=
    ((names.map Sum.inl).append data).congr fun _ => by simp [cells]
  have targets : Frames (rows J (branches G)) fun i => target (β := β) (L i.1) i.2 :=
    (sites.const [(none,some none)]).append (sites.map register)
  refine ((printSources source).append (targets.join power.branchCount)).congr fun x => ?_
  rw [layout,branches,List.flatMap_map]

end Matching

open Matching

set_option synthInstance.maxSize 2048 in
theorem Frames.matchKeys [Alphabet β]
    (source : Frames J fun x =>
      (src x).flatMap fun e => enclose (e.1.map Sum.inl ++ e.2.map Sum.inr))
    (bits : Meter J G) (width : Meter J L) (power : Meter J fun x => 2^G x)
    (size : ∀ x e, e ∈ src x → e.1.length = G x ∧ e.2.length = L x)
    (pos : ∀ x, 0 < L x) (le : ∀ x, G x ≤ L x)
    (count : ∀ x, (src x).length ≤ C*2^G x)
    (space : Fits J fun x => 2^G x*L x)
    (time : ∀ b x, x ∈ J b → (2^G x*L x)^2 ≤ D*(b+1)) :
    Frames (rows J (branches G)) fun i => find (src i.1) i.2 := by
  let t (x) := layout (src x) (L x) (Fan.names (G x))
  let k (x) := (2*(t x).length+1)*(t x).length
  have enough (b x) (hx : x ∈ J b) : k x ≤ 3*(2*C+3)^2*D*(b+1) := by
    rw [Nat.mul_assoc]
    exact (clock (size x) (pos x) (le x) (count x)).trans (Nat.mul_le_mul_left _ (time b x hx))
  have result (x) := run (size x) (Fan.names (G x)) fun _ h => Fan.mem.mp h
  choose u done out using result
  have start : Frames J t := printLayout source bits width power le space
  have finish : Frames J u := start.shuttles reader.circuit.motor none enough done
  have data := ((finish.map Receiver.showCell).filterMap id).filterMap read
  refine Frames.split (((data.append (data.const [none])).drop (bits.const 1)).congr ?_)
  intro x
  rw [branches,List.flatMap_map]
  exact out x

end CellularAutomata.Advice.Unary
