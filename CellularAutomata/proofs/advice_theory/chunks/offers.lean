import CellularAutomata.proofs.advice_theory.chunks.snapshots
import CellularAutomata.proofs.advice_theory.chunks.match_trials

/-!
# Converting sampled data cells to fixed-size trials

The order is channel, then station. Padding an incomplete page is
safe: even these trials must pass the full endpoint check. A full
page is read without alteration, including its high-key bits.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Rectangle Station Matching

namespace Offers

variable {β : Type} [Alphabet β]

def saved (L : ℕ) (p : Word (Bool × β)) :=
  List.ofFn fun j : Fin L => p.reverse[j.val]?

def trial (r : Rectangle) (p : Word (Bool × β)) : Entry β :=
  let w := (saved r.L p).reverse.map (·.getD default)
  ((w.take r.G).map Prod.fst,w.map Prod.snd)

theorem complete (r : Rectangle) {p : Word (Bool × β)} (full : p.length = r.L) :
    trial r p = ((p.take r.G).map Prod.fst,p.map Prod.snd) := by
  have eq : saved r.L p = p.reverse.map some := by
    apply List.ext_getElem (by simp [saved,full])
    intro i _ hi
    simp [saved,List.getElem?_eq_getElem (by simpa using hi : i < p.reverse.length)]
  simp [trial,eq,List.map_map,Function.comp_def]

variable (T : Reader (Label β) β) (w : Fin 12) (D : ℕ) (r : Rectangle) (u : Word Bool)

abbrev Channel := Fin (2*bins D) × Bool × T.Slot

noncomputable def channels := (Finset.univ : Finset (Channel T D)).toList

def record (c : Channel T D) (v : Word Bool) :=
  page r.L (Terminal.input T w r u) (boundary D (r.n-r.G) (epoch r.L) c.1.val) v c.2.1 c.2.2

def line (c : Channel T D) :=
  (Fan.prefixes r.G).map fun v => trial r (record T w D r u c v)

noncomputable def all := (channels T D).flatMap (line T w D r u)

theorem count : (all T w D r u).length ≤ ((channels T D).length*2)*2^r.G := by
  rw [all,List.length_flatMap]
  simp only [line,List.length_map,List.map_const',List.sum_replicate,smul_eq_mul]
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Fan.count_prefixes _)

theorem size (ok : r.Valid) (e : Entry β) (mem : e ∈ all T w D r u) :
    e.1.length = r.G ∧ e.2.length = r.L := by
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  simp [trial,saved,ok.group.2]

variable {T D r} {P : ℕ → Prop} [DecidablePred P] {I : Type} [Alphabet I] {e : Edges I β}
    {s : Subtype P → Rectangle} {a : ℕ}

private theorem one (j : Assigned e s) (h : Sheet (jobs P) s T D a) (c : Channel T D) :
    Frames (groups (jobs P) s) fun i =>
      (line T w D (s i.1) i.2 c).flatMap (enclose ∘ Matching.payload) := by
  let _ : Inhabited (Letter β) := ⟨.inl false⟩
  let Z := Subtype P × Word Bool
  let g (i : Z) := (s i.1).G
  let l (i : Z) := (s i.1).L
  let xs := StationLayout.records g
  let J := groups (jobs P) s
  let data (q : Z × Word Bool) := record T w D (s q.1.1) q.1.2 c q.2
  obtain ⟨n,width,cols⟩ := StationLayout.enumerate h.groupG h.groupL h.groupPower
    (fun i => (h.valid i.1).group.2) (fun i => (h.valid i.1).live) h.stations
  have cells : Frames (rows J xs) fun q => saved (l q.1) (data q) := by
    refine width.units.fill (fun q => by simp [l,saved]) ?_
    refine (j.snapshots h w c.1.val c.2.1 c.2.2).congr fun b => ?_
    simp only [rows,StationLayout.records,List.flatMap_assoc,List.flatMap_map,
      Terminal.reading,Plate.result,l,saved,data,record]
  have bits : Meter (rows J xs) fun q => g q.1 := cols.bits
  have words := cells.rev.map (·.getD default)
  have entries : Frames (rows J xs) fun q =>
      Matching.payload (trial (s q.1.1) (data q)) :=
    ((words.take bits).map (fun p => Sum.inl p.1)).append (words.map fun p => Sum.inr p.2)
      |>.congr fun _ => by simp [Matching.payload,trial,l,g,List.map_map,Function.comp_def]
  refine ((entries.act enclose (From.input _ _).enclose (by simpa using entries.fit)).join n).congr ?_
  intro i
  simp only [xs,g,StationLayout.records,line,List.flatMap_map,data,Function.comp_def]

theorem printed (j : Assigned e s) (h : Sheet (jobs P) s T D a) :
    Frames (groups (jobs P) s) fun i =>
      (all T w D (s i.1) i.2).flatMap (enclose ∘ Matching.payload) := by
  unfold all
  induction channels T D with
  | nil => exact h.groupL.units.const []
  | cons c cs ih =>
    exact ((one w j h c).append ih).congr fun _ => (List.flatMap_append ..).symm

end Offers
end CellularAutomata.Advice.Unary
