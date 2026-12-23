import CellularAutomata.proofs.advice_theory.chunks.checks
import CellularAutomata.proofs.advice_theory.chunks.captured

/-!
# Exact packet printing with output-sensitive repairs

Charge the square of the packet length only at a destination with
no correct trial. Concatenating the low and high keys enumerates
the full address book without repetitions.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Rectangle Checks

variable {β I X : Type} [Alphabet β] {T : Reader (Label β) β} {D a : ℕ}
    {A : Advice Unit β} {J : ℕ → List X} {r : X → Rectangle}

noncomputable def charge (T : Reader (Label β) β) (A : Advice Unit β) (s : Rectangle) :=
  (s.ask β).weight*((s.ask β).discards T (lifted A)).card

namespace Sheet

private theorem bound (T : Reader (Label β) β) (A : Advice Unit β) (s : Rectangle) :
    let fee := fun v => if s.raw v ∈ (s.ask β).discards T (lifted A) then 2^s.G else 0
    ((Fan.names s.k).map fee).sum ≤ charge T A s := by
  intro fee
  let bad := (s.ask β).discards T (lifted A)
  let lose := fun v => s.raw v ∈ bad
  have card : ((Fan.names s.k).toFinset.filter lose).card ≤ bad.card :=
    Finset.card_le_card_of_injOn (s.raw (β := β))
      (fun _ hv => (Finset.mem_filter.mp hv).2) (raw_injective s).injOn
  rw [← List.sum_toFinset fee (Fan.unique _)]
  unfold fee
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ card

private theorem paired (f : Word Bool → ℕ) (l k : ℕ) :
    ((Fan.names (l+k)).map f).sum =
      ((Fan.names l).map fun u => ((Fan.names k).map fun v => f (u ++ v)).sum).sum := by
  rw [← Fan.parts,List.map_flatMap,List.flatMap_def,List.sum_flatten]
  simp only [List.map_map,Function.comp_def]

theorem budget (h : Sheet J r T D a) (z w : Fin 12) (align : ∀ x, (r x).lane z = w)
    (cover : T.Covers (lifted A).retainInput) (cost : UniformLocal.Pace.Bounds T D)
    (paid : Fits J fun x => charge T A (r x)) :
    Fits (places J r) fun i =>
      let s := r i.1.1
      if (i.2,want A z s i.1.2 i.2) ∈ Offers.all T w D s i.1.2 then 0 else s.L*s.L := by
  classical
  rw [places,Fits.rows,groups,Fits.rows]
  refine paid.mono fun x => ?_
  simp only [branches,List.map_map,Function.comp_def]
  let s := r x
  have fee := bound T A s
  let bill (v : Word Bool) :=
    if s.raw v ∈ (s.ask β).discards T (lifted A) then 2^s.G else 0
  have split := paired bill (s.k-s.G) s.G
  rw [Nat.sub_add_cancel (h.valid x).group.1] at split
  refine le_trans ?_ (split.symm.le.trans fee)
  apply List.sum_le_sum
  intro u hu
  have bits : u.length = s.k-s.G := Fan.mem.mp hu
  apply List.sum_le_sum
  intro v hv
  have high : v.length = s.G := Fan.mem.mp hv
  split
  · exact Nat.zero_le _
  next miss =>
    have far : Far T (lifted A) s.G (s.raw (u ++ v)) := by
      by_contra safe
      have trial := Offers.offered (z := z) (h.ready x) (h.power x) bits high cover cost safe
      rw [align] at trial
      apply miss
      rwa [want,low,ite_eq_left bits]
    have mem : s.raw (u ++ v) ∈ (s.ask β).discards T (lifted A) :=
      Finset.mem_filter.mpr ⟨raw_mem (by
        rw [List.length_append,bits,high,Nat.sub_add_cancel (h.valid x).group.1]),far⟩
    unfold bill
    rw [ite_eq_left mem]
    exact (h.ready x).paid

end Sheet

variable {P : ℕ → Prop} [DecidablePred P] [Alphabet I] {e : Edges I β}
    {s : Subtype P → Rectangle}

theorem Assigned.packets (j : Assigned e s) (h : Sheet (jobs P) s T D a)
    (z w : Fin 12) (align : ∀ x, (s x).lane z = w)
    (cl : A.rt_closed) (cover : T.Covers (lifted A).retainInput) (cost : UniformLocal.Pace.Bounds T D)
    (paid : Fits (jobs P) fun x => charge T A (s x)) :
    Frames (places (jobs P) s) fun i => expected A (s i.1.1) z (i.1.2 ++ i.2) := by
  let C := tests A cl w
  have run := Frames.matchTrials (J := groups (jobs P) s) (β := β)
    (G := fun i => (s i.1).G) (L := fun i => (s i.1).L)
    (C := (Offers.channels T D).length*2) (D := 4)
    (src := fun i => Offers.all T w D (s i.1) i.2)
    (want := fun i => want A z (s i.1) i.2) (test := fun i => test C (s i.1) i.2)
    (Offers.printed w j h) h.groupG h.groupL h.groupPower
    (fun i => Offers.size T w D (s i.1) i.2 (h.valid i.1)) (fun i => (h.valid i.1).live)
    (fun i => (h.valid i.1).group.2) (fun i => Offers.count T w D (s i.1) i.2) h.slots h.matching
    (fun i v _ => expected_length A (s i.1) z (low (s i.1) i.2 ++ v)) (probes j h C)
    (fun i v p bits size => by
      unfold C
      rw [← align i.1]
      exact word A cl z (h.valid i.1) bits size)
    (fun i v l b bits lt => by
      unfold C
      rw [← align i.1]
      exact single A cl z (h.valid i.1) bits lt b)
    (h.budget z w align cover cost paid)
  refine run.pack.congr fun b => List.flatMap_congr ?_
  intro i hi
  obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp hi
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
  obtain ⟨x,_,mem⟩ := List.mem_flatMap.mp hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  unfold lowBits at hu
  simp only [Function.comp_apply,want,low,ite_eq_left (Fan.mem.mp hu)]

end CellularAutomata.Advice.Unary
