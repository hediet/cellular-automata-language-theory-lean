import CellularAutomata.proofs.uniform_local.packing.print
import CellularAutomata.proofs.uniform_local.packing.rounds

/-!
# Feeding the verification run with physical snapshots

Use all the pages of a group once per fixed mesh/sign/slot. There is
no need to sort the reports, eliminate duplicates, or discover which
station is on a real right descent. The low address bits are supplied
by the branch, not copied into each chain.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open Rectangle

namespace Rectangle.Extract

variable {β : Type} [Alphabet β] (r : Rectangle) (p : Script (Wire β)) (m : ℕ)
    (T : Reader (Label β) β) (z : Fin 12) (D H : ℕ)

abbrev Panel (G m : ℕ) := Word Bool → Ports G m

def Mounted (f : Panel r.G m) :=
  ∀ u : Word Bool, u.length = r.k-r.G → Linked r p m u (f u)

noncomputable def supplied (f : Panel r.G m) :=
  Trial.proposals r ((groups r T D).flatMap fun a =>
    prints r p m T z D H a.1 (f a.1) a.2.1 a.2.2.1 a.2.2.2)

omit [Alphabet β] in
private theorem shorten (x : List (Word Bool × Word β)) :
    Trial.proposals r (x.filter fun e => decide (e.2.length = r.L)) = Trial.proposals r x := by
  simp only [Trial.proposals,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  simp [Bool.and_comm]

variable {r p m T D H}

theorem supply {f : Panel r.G m} (ready : r.Ready T D H (epoch r.L)) (wires : Mounted r p m f)
    {l : ℕ} (g : r.G = 2*l) (power : r.L = 2^l) :
    supplied r p m T z D H f =
      Trial.proposals r ((roster r T D H).map (r.report T D H (epoch r.L) z)) := by
  rw [supplied,← shorten r ((roster r T D H).map _)]
  apply congrArg (Trial.proposals r)
  have report (a : Word Bool × Fin (2*bins D) × Bool × T.Slot) (ha : a ∈ groups r T D) :
      prints r p m T z D H a.1 (f a.1) a.2.1 a.2.2.1 a.2.2.2 =
        (Fan.prefixes r.G).filterMap (request r T z D H a.1 a.2.1 a.2.2.1 a.2.2.2) := by
    have len := Fan.mem.mp (List.mem_product.mp (show (a.1,a.2) ∈ groups r T D from ha)).1
    exact printed z _ _ _ ready len (wires _ len) g power
  rw [List.flatMap_congr report]
  rw [roster,← List.filterMap_eq_filter,List.filterMap_map,List.filterMap_filter]
  simp only [SProd.sprod,List.product,List.filterMap_map,List.filterMap_flatMap,request,
    Function.comp_def,Option.guard,decide_eq_true_eq,ite_and]

end Rectangle.Extract

namespace Batch

open Rectangle.Extract

variable {β : Type} [Alphabet β] (b : Batch) (P : Kit β)

def Feeds :=
  ∀ (i : Fin 11) (z : Fin 12) n, n ∈ b.large P →
    let r := b.frame P i n
    let p := b.extract P i
    let m := 2+P.a+2
    (∃ f, Mounted r p m f) ∧
      ∀ f, Mounted r p m f → supplied r p m P.T z P.D b.H f = b.proposals P i z n

def extra := 11*12*12*(3*Station.Cursor.stride)

/-- Allow rows `0,...,3*H` for every extraction. The original
deadline already includes the propagation length of each tape. -/
noncomputable def spaced := b.rounds P + extra*b.H

variable {A : Advice Unit β} {P b}

theorem supplies (fit : b.Fits) (ok : P.Correct A) : b.Feeds P := by
  intro i z n job
  let r := b.frame P i n
  let p := b.extract P i
  have ready : r.Ready P.T P.D b.H (epoch r.L) := (sized fit ok job).ready i
  have sub : ∀ w ∈ ((script r β P.a).visit
      (List.replicate (r.n-r.d) (Station.bare (blank β)))).2, w ∈ (p.visit []).2 :=
    fun w h => (Script.requests _ (before fit) w).mpr ⟨n,job,h⟩
  have depth : p.depth ≤ 2+P.a+2 := extract_depth i
  constructor
  · refine ⟨fun u v j => p.pin (2+P.a+2) (Station.program (r.stemWord u ++ v.map digit)
      r.n r.G r.clocks (Station.hot j)),fun u bits v hv j => ?_⟩
    exact p.pinned depth (sub _ (visit ready.valid _ bits hv j))
  intro f links
  rw [supply z ready links (l := level P.a (b.d n)) rfl rfl,proposals,seen]
  refine congrArg (Trial.proposals r) (List.map_congr_left ?_)
  intro c h
  have mem := (List.mem_toFinset.mpr h)
  rw [roster_set _ _ _ ready.valid] at mem
  exact (report_eq z ready.valid (clocks_eq r (l := level P.a (b.d n)) rfl) sub depth
    (Nat.add_le_add_left (fit _ (Finset.mem_filter.mp job).1).2.1 _) c mem).symm

theorem paced (h : A.IsUniformlyLocallySimulatable) :
    ∃ (P : Kit β) (C : ℕ), ∀ b : Batch, 0 < b.H → b.Fits →
      b.spaced P ≤ C*(2*b.H+∑ n ∈ b.jobs, b.d n) ∧ b.Feeds P ∧
      ∀ n ∈ b.jobs, b.word P n = ((answer A n).drop (b.start n)).map some := by
  obtain ⟨P,K,ok,bill⟩ := Kit.exists_correct A h
  obtain ⟨B,price⟩ : ∃ B, P.Linear B := ⟨_,Kit.linear ok bill⟩
  refine ⟨P,(1+11*12*(12*3))*clock β B+extra,fun b pos fits =>
    ⟨?_,supplies fits ok,fun _ => word_eq fits ok⟩⟩
  rw [spaced,Nat.add_mul]
  exact Nat.add_le_add (linear fits ok pos price) (Nat.mul_le_mul_left _ (by omega))

end Batch
end CellularAutomata.UniformLocal.Pace.Packing
