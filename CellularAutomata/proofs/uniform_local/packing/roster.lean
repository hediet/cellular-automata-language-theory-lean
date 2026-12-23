import CellularAutomata.proofs.uniform_local.packing.trials
import CellularAutomata.proofs.uniform_local.packing.wiring
import Mathlib.Data.List.ProdSigma

/-!
# Ordering the work at each group

The only arbitrary orderings are on fixed finite alphabets. Verification
keeps duplicates, in station order. Repair follows the binary fan and
uses only the flags left by verification.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Rectangle

variable {β : Type} [Alphabet β] (r : Rectangle)

namespace Extract

variable (T : Reader (Label β) β) (D H : ℕ)

noncomputable def groups : List (Word Bool × Fin (2*bins D) × Bool × T.Slot) :=
  Fan.names (r.k-r.G) ×ˢ Finset.univ.toList

noncomputable def roster : List (Ticket T D) :=
  ((groups r T D ×ˢ Fan.prefixes r.G).map fun x =>
    (r.raw (β := β) (x.1.1 ++ x.2),x.1.2)).filter fun c => decide
    (r.n < c.1.length+r.G ∧ boundary D H (epoch r.L) c.2.1.val * epoch r.L < c.1.length)

omit [Alphabet β] in
private theorem unique : (roster r T D H).Nodup := by
  apply List.Nodup.filter
  unfold groups
  apply List.Nodup.map_on _ (((Fan.unique _).product (Finset.nodup_toList _)).product
    (Fan.unique_prefixes _))
  rintro ⟨⟨u,i⟩,v⟩ h ⟨⟨w,j⟩,x⟩ g eq
  have hu := Fan.mem.mp (List.mem_product.mp (List.mem_product.mp h).1).1
  have hw := Fan.mem.mp (List.mem_product.mp (List.mem_product.mp g).1).1
  have names : u ++ v = w ++ x := raw_injective r (Prod.mk.inj eq).1
  have slots : i = j := (Prod.mk.inj eq).2
  have same : u = w := by
    have split := congrArg (List.take (r.k-r.G)) names
    rwa [← hu,List.take_left,hu,← hw,List.take_left] at split
  subst w
  rw [List.append_cancel_left names,slots]

variable {r}

private theorem station {ds : Word Bool} (lt : ds.length ≤ r.k) :
    r.raw ds ∈ r.stations β := by
  refine Finset.mem_biUnion.mpr ⟨ds.length,Finset.mem_range.mpr (by omega),?_⟩
  refine Finset.mem_image.mpr ⟨fun i => ds[i.val],Finset.mem_univ _,?_⟩
  simp [address,ask,raw_eq]
  exact List.ext_getElem (by simp) (fun i _ _ => by simp)

theorem roster_set (ok : r.Valid) :
    (roster r T D H).toFinset = r.tickets T D H (epoch r.L) := by
  ext c
  simp only [List.mem_toFinset,roster,List.mem_filter,Finset.mem_univ,and_true,
    decide_eq_true_eq,tickets,Finset.mem_filter,Finset.mem_product]
  refine and_congr_left fun ⟨late,_⟩ => ?_
  unfold groups
  constructor
  · intro h
    obtain ⟨⟨⟨u,j⟩,v⟩,mem,rfl⟩ := List.mem_map.mp h
    have len := Fan.mem.mp (List.mem_product.mp (List.mem_product.mp mem).1).1
    have last := Fan.mem_prefixes.mp (List.mem_product.mp mem).2
    have := ok.group.1
    exact station (by simp only [List.length_append];omega)
  intro mem
  obtain ⟨le,eq⟩ := station_code _ mem
  have len : c.1.length = (r.ask β).stem.length+(r.code c.1).length := by
    calc
      _ = (r.raw (β := β) (r.code c.1)).length := congrArg List.length eq.symm
      _ = _ := by rw [raw_eq,List.length_append,List.length_map]
  have := stem_size ok β
  refine List.mem_map.mpr ⟨(((r.code c.1).take (r.k-r.G),c.2),(r.code c.1).drop (r.k-r.G)),?_,?_⟩
  · simp [List.mem_product]; omega
  simp only [List.take_append_drop,eq]

theorem roster_size (ok : r.Valid) :
    (roster r T D H).length = (r.tickets T D H (epoch r.L)).card := by
  rw [← roster_set T D H ok,List.toFinset_card_of_nodup (unique ..)]

end Extract

namespace Trial

def proposals (l : List (Word Bool × Word β)) : List (Probe β) :=
  (l.filter fun e => decide (e.1.length = r.k ∧ e.2.length = r.L)).map fun e =>
    (e.1,e.2.map some)

noncomputable def masks (miss : Finset (Word Bool)) : List (Probe β) :=
  (((Fan.names r.k).filter fun ds => decide (ds ∈ miss)) ×ˢ
    (List.range r.L ×ˢ Finset.univ.toList)).map fun q => (q.1,r.mask q.2.1 q.2.2)

theorem proposals_set (l : List (Word Bool × Word β)) :
    (proposals r l).toFinset = checks r l.toFinset := by
  ext e
  simp only [proposals,checks,List.mem_toFinset,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Finset.mem_image,Finset.mem_filter]

private theorem selected {miss : Finset (Word Bool)} (bits : miss ⊆ book r.k) :
    ((Fan.names r.k).filter fun ds => decide (ds ∈ miss)).toFinset = miss := by
  ext ds
  simp only [List.mem_toFinset,List.mem_filter,Fan.mem,decide_eq_true_eq]
  exact and_iff_right_of_imp (fun h => mem_book.mp (bits h))

theorem masks_set {miss : Finset (Word Bool)} (bits : miss ⊆ book r.k) :
    (masks (β := β) r miss).toFinset = repairs r miss := by
  ext e
  simp only [masks,repairs,Finset.mem_image,List.mem_toFinset,List.mem_map]
  refine exists_congr fun q => and_congr_left fun _ => ?_
  obtain ⟨ds,i,v⟩ := q
  rw [List.mem_product,List.mem_product,← List.mem_toFinset,selected r bits]
  simp

theorem masks_length {miss : Finset (Word Bool)} (bits : miss ⊆ book r.k) :
    (masks (β := β) r miss).length = miss.card * (r.L * Fintype.card β) := by
  rw [masks,List.length_map,List.length_product,
    ← List.toFinset_card_of_nodup ((Fan.unique _).filter _),selected r bits]
  simp [List.length_product]

end Trial
end CellularAutomata.UniformLocal.Pace.Packing.Rectangle
