import CellularAutomata.proofs.uniform_local.pace.short_votes
import CellularAutomata.proofs.advice_theory.marker_future_variation

/-!
# Paying for guesses made before a mark

Mark the requested tick, and put a second mark at an arbitrary fixed
distance after it. Before either mark is visible, all these inputs share
one run. A table/tick pair in that run can predict at most one first
mark and, if it predicts both marks, at most one distance.

The charge is a function of the input *strictly before* the first mark.
It is fixed before choosing the observer or the number of distances.
-/

namespace CellularAutomata.UniformLocal.Pace.Votes

open CellAutomaton

variable {α β I : Type}

abbrev Tagged (α : Type) := (α × Bool) × Bool
abbrev Reader (α β : Type) := Table (Option (Tagged α)) (Option (Tagged α × β))

def tagged (p : Word α) (k j : ℕ) : Word (Tagged α) := mark (mark p k) (k+j)

@[simp] theorem tagged_len (p : Word α) (k j : ℕ) : (tagged p k j).length = p.length := by
  simp [tagged]

def underlying (x : Tagged α) := x.1.1
def first (x : Tagged α) := x.1.2

@[simp] theorem tagged_raw (p : Word α) (k j : ℕ) : (tagged p k j).map underlying = p := by
  simp [tagged,show @underlying α = Prod.fst ∘ Prod.fst from rfl,← List.map_map]

@[simp] theorem tagged_first (p : Word α) (k j : ℕ) :
    (tagged p k j).map first = marker_list p.length k := by
  simp [tagged,show @first α = Prod.snd ∘ Prod.fst from rfl,← List.map_map]

@[simp] theorem tagged_second (p : Word α) (k j : ℕ) :
    (tagged p k j).map Prod.snd = marker_list p.length (k+j) := by
  simp [tagged]

def color (α : Type) [Alphabet α] (j : ℕ) : CArtTransducer (α × Bool) (Tagged α) :=
  let C := ca_trace_id_word (α × Bool)
  C ⨂ delay (C.map_project Prod.snd) j

theorem color_rt [Alphabet α] (p : Word α) (k j : ℕ) (pos : 0 < k) :
    (color α j).trace_rt (mark p k) = tagged p k j := by
  let C := (ca_trace_id_word (α × Bool)).map_project Prod.snd
  have bit (t : ℕ) (lt : t < p.length) : C.trace (mark p k) t = (t+1 == k) := by
    have eq : C.trace_rt (mark p k) = marker_list p.length k := by
      simp [C,trace_rt_of_map_project]
    simpa only [trace_rt,length_mark,marker_list,List.getElem?_map,List.getElem?_range lt,
      Option.map_some,Option.some.injEq] using congrArg (fun l => l[t]?) eq
  rw [color,ca_zip_trace_rt,ca_trace_id_scan_temporal,id_eq,tagged]
  change _ = (mark p k).zip (marker_list (mark p k).length (k+j))
  apply congrArg ((mark p k).zip ·)
  apply List.ext_getElem (by simp [marker_list_len])
  intro i hi _
  have lt : i < p.length := by simpa using hi
  simp only [trace_rt,marker_list,List.getElem_map,List.getElem_range,delay_at]
  rw [bit (i-j) ((Nat.sub_le ..).trans_lt lt)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  omega

private theorem early {p : Word α} {m k : ℕ} (le : m ≤ p.length) (lt : m < k) :
    (mark p k).take m = mark (p.take m) 0 := by
  rw [mark,mark,List.zip_eq_zipWith,List.take_zipWith,marker_list_take le,
    marker_list_of_out_of_range m k (.inr lt),List.length_take_of_le le]
  rfl

variable [Alphabet I] (F : I → Reader α β)

private def guessed (p : Word α) (z : ℕ × I) :=
  (endpoint (F z.2) (tagged (p.take (z.1+1)) 0 0)).payload

def claims (u : Word α) :=
  (Finset.range u.length ×ˢ (Finset.univ : Finset I)).filter fun z =>
    let v := guessed F u z
    u.length+1 ≤ v.length ∧ (v.map Prod.fst).map first = marker_list v.length (u.length+1)

def charge (u : Word α) := (claims F u).card

def earlySites (u : Word α) (j : ℕ) :=
  (claims F u).filter fun z =>
    let v := guessed F u z
    u.length+1+j ≤ v.length ∧ (v.map Prod.fst).map Prod.snd = marker_list v.length (u.length+1+j)

theorem total_charge (p : Word α) :
    ∑ i ∈ Finset.range p.length, charge F (p.take i) ≤ p.length * Fintype.card I := by
  let sites := fun i => claims F (p.take i)
  have reads (i) (hi : i ∈ Finset.range p.length) (z) (hz : z ∈ sites i) :
      z.1 < p.length ∧ i+1 ≤ (guessed F p z).length ∧
        ((guessed F p z).map Prod.fst).map first = marker_list (guessed F p z).length (i+1) := by
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hz
    have lt := Finset.mem_range.mp (Finset.mem_product.mp mem).1
    have le := (Finset.mem_range.mp hi).le
    rw [List.length_take_of_le le] at lt
    refine ⟨lt.trans_le le,?_⟩
    simpa only [guessed,List.length_take_of_le le,List.take_take,
      min_eq_left (show z.1+1 ≤ i from lt)] using hit
  have apart : (Finset.range p.length : Set ℕ).PairwiseDisjoint sites := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro z left right
    obtain ⟨_,len,one⟩ := reads _ hi _ left
    exact ne (Nat.succ.inj (marker_list_inj len (by omega)
      (one.symm.trans (reads _ hj _ right).2.2)))
  unfold charge
  rw [← Finset.card_biUnion apart,← Finset.card_univ,← Finset.card_range p.length,
    ← Finset.card_product,Finset.card_range]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (reads i hi z mem).1,Finset.mem_univ _⟩

theorem colors_charge (u : Word α) (g : ℕ) :
    ∑ j : Fin g, (earlySites F u j.val).card ≤ charge F u := by
  have apart : (↑(Finset.univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint
      (fun j => earlySites F u j.val) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro z left right
    obtain ⟨len,one⟩ := (Finset.mem_filter.mp left).2
    have same := marker_list_inj len (by omega) (one.symm.trans (Finset.mem_filter.mp right).2.2)
    exact ne (Fin.ext (Nat.add_left_cancel same))
  rw [← Finset.card_biUnion apart]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..)

theorem early_hit [Alphabet α] (A : Advice α β) (p : Word α) (s : Word (Tagged α))
    {k j r : ℕ} {z : ℕ × I} (before : z.1 < k-1) (low : k+j ≤ r) (high : r ≤ p.length)
    (hit : endpoint (F z.2) ((tagged p k j).take (z.1+1)) =
      root (((A.lift underlying).retainInput (tagged p k j ++ s)).take r)) :
    z ∈ earlySites F (p.take (k-1)) j := by
  let w := tagged p k j ++ s
  let v := ((A.lift underlying).retainInput w).take r
  have len : v.length = r := List.length_take_of_le (by simp [w];omega)
  have raw : v.map Prod.fst = (tagged p k j).take r := by
    rw [List.map_take,Advice.retainInput_fst]
    exact List.take_append_of_le_length (by simpa)
  have same : (tagged p k j).take (z.1+1) =
      tagged ((p.take (k-1)).take (z.1+1)) 0 0 := by
    rw [tagged,early (by simp;omega) (by omega),early (by omega) (by omega),List.take_take,
      min_eq_left (by omega)]
    rfl
  rw [same] at hit
  have eq : guessed F (p.take (k-1)) z = v := by
    rw [guessed,hit,root,tip_payload _ _ (by omega)]
  rw [earlySites,Finset.mem_filter,claims,Finset.mem_filter]
  simp only [eq,len,raw,List.map_take,tagged_first,tagged_second,marker_list_take high,
    List.length_take_of_le (show k-1 ≤ p.length by omega),Nat.sub_add_cancel (show 1 ≤ k by omega)]
  exact ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr before,Finset.mem_univ _⟩,
    by omega,trivial⟩,low,trivial⟩

end CellularAutomata.UniformLocal.Pace.Votes
