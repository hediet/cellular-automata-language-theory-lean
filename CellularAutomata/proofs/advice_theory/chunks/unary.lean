import CellularAutomata.proofs.advice_theory.chunks.blueprint

/-!
# Uniform simulation on unary inputs is exactly chunking

Keep only the new part of each successive strip. Once a strip
reaches the gates all further strips contribute the empty word.
The gates and every small request are read by the direct printer.
-/

namespace CellularAutomata.Advice

variable {β : Type} [Alphabet β] {A : Advice Unit β}

namespace Unary

open UniformLocal.Pace.Packing Rectangle

variable {I : Type} [Alphabet I] {e : Edges I β}

namespace Blueprint

private theorem extend (A : Advice Unit β) (r : Rectangle) (le : r.d ≤ r.n) (i : Fin 11) :
    let w := (answer A r.n).drop (r.n-r.d)
    let a := reach r i.val
    let b := reach r (i.val+1)
    w.take a ++ ((strip A (r.slice i)).take (b-a)).reverse = w.take b := by
  intro w a b
  have bounds : a ≤ b ∧ b ≤ a+12*r.width ∧ b ≤ r.d := by
    unfold a b reach
    rw [Nat.mul_succ]
    omega
  have stop : (r.slice i).stop-(r.n-r.d) = b := offset le i
  have split : w.take a ++ (w.drop a).take (b-a) = w.take b := by
    rw [← List.take_add,Nat.add_sub_of_le bounds.1]
  rw [← split]
  apply congrArg (w.take a ++ ·)
  have size : (strip A (r.slice i)).length = 12*r.width := by
    rw [strip,List.length_map,List.length_range]; rfl
  have width : w.length = r.d := by simp [w,Nat.sub_sub_self le]
  apply List.ext_getElem (by
    simp only [List.length_reverse,List.length_take,size,List.length_drop,width]
    omega)
  intro j hj _
  simp only [List.length_reverse,List.length_take,size] at hj
  rw [List.getElem_reverse,List.getElem_take,List.getElem_take,List.getElem_drop]
  simp only [strip,List.getElem_map,List.getElem_range,List.length_take,List.length_map,
    List.length_range,w,List.getElem_drop]
  change (answer A r.n)[(r.slice i).stop-(min (b-a) (12*r.width)-1-j+1)]?.getD default = _
  have index : (r.slice i).stop-(min (b-a) (12*r.width)-1-j+1) = r.n-r.d+(a+j) := by omega
  rw [index,List.getElem?_eq_getElem (by rw [answer_length]; omega)]
  rfl

variable {T : Reader (Label β) β} {D a c : ℕ}

theorem interior (u : Blueprint T D a c) (plan : e.Ledger) (cl : A.rt_closed)
    (cover : T.Covers (lifted A).retainInput) (cost : UniformLocal.Pace.Bounds T D) :
    ∃ g, Tail e.lengths g ∧ Frames series (core A e.lengths g) := by
  let large (t : ℕ) := c ≤ e.lengths (t+1)
  let r (n : ℕ) := shape a n (e.lengths n)
  let g (n : ℕ) := if c ≤ e.lengths n then (r n).L+(r n).k else e.lengths n
  have active : Selected large := Selected.cutoff plan.sizes c
  have ok (t : ℕ) (big : large t) := u.size _ _ big (plan.bound t)
  have le (t : ℕ) : g (t+1) ≤ e.lengths (t+1) := by
    unfold g
    split
    next big =>
      have : 32*((r (t+1)).L+(r (t+1)).k+1) ≤ e.lengths (t+1) :=
        ((ok t big).ready 0).valid.tail
      omega
    exact le_rfl
  let stop (j : ℕ) (x : Subtype large) := reach (r (x.val+1)) j
  have run (j : ℕ) (hj : j ≤ 11) : Meter (jobs large) (stop j) ∧
      Frames (jobs large) fun x => (part A e.lengths x.val).take (stop j x) := by
    induction j with
    | zero =>
      have d := active.meter plan.sizes
      simpa [stop,reach] using And.intro (d.const 0) (d.units.const ([] : Word β))
    | succ j ih =>
      obtain ⟨prev,data⟩ := ih (by omega)
      let i : Fin 11 := ⟨j,hj⟩
      have h := u.sheet plan i active (fun t => t.property)
      have next : Meter (jobs large) (stop (j+1)) :=
        h.offset.units.congr fun x => congrArg (fun k => List.replicate k ())
          (offset (r := r (x.val+1)) (plan.bound x.val) i)
      have block := u.print plan i cl cover cost
      exact ⟨next,(data.append (block.take (next.sub prev)).rev).congr
        fun x => extend A (r (x.val+1)) (plan.bound x.val) i⟩
  have front : Frames series (core A e.lengths g) := by
    refine (active.extend (run 11 le_rfl).2).congr fun t => ?_
    by_cases big : large t
    · have hi : e.lengths (t+1) < 128*(r (t+1)).width := (ok t big).upper
      rw [dite_eq_left big,core]
      dsimp only [g]
      rw [ite_eq_left big]
      apply congrArg ((part A e.lengths t).take ·)
      exact min_eq_left (show e.lengths (t+1)-((r (t+1)).L+(r (t+1)).k) ≤
        12*(r (t+1)).width*11 by omega)
    unfold large at big
    simp [large,big,core,g]
  have meter : Meter series fun t => g (t+1) := by
    refine (plan.sizes.sub front.length).units.congr fun t => ?_
    simp [core,part,Tiers.answers,Nat.sub_sub_self (plan.bound t),Nat.sub_sub_self (le t)]
  refine ⟨g,⟨le,meter,(plan.sizes.fits.mul (c+1)).mono fun t => ?_⟩,front⟩
  unfold g
  split
  next big =>
    exact (layout_bound (ok t big)).1.trans (Nat.le_mul_of_pos_left _ (by omega))
  next small => exact Nat.mul_le_mul_right _ (by omega)

end Blueprint

theorem Edges.Ledger.flat (plan : e.Ledger) (h : A.IsUniformlyLocallySimulatable) :
    Flat A e.lengths := by
  obtain ⟨T,D,_,cover,cost,_⟩ := confinement h (fun _ : Label β => ())
  obtain ⟨a,c,u⟩ := Blueprint.choose T D
  obtain ⟨_,tail,front⟩ := u.interior plan h.toRtClosed cover cost
  exact (plan.remove h.toRtClosed tail).2.mpr front

end Unary

theorem IsUniformlyLocallySimulatable.unary_chunked (h : A.IsUniformlyLocallySimulatable) :
    A.IsChunked := by
  obtain ⟨_,_,_,plan,_,iff⟩ := Unary.for_ledger h
  exact iff.mpr (plan.flat h)

theorem unary_chunked_iff_uniform (A : Advice Unit β) :
    A.IsChunked ↔ A.IsUniformlyLocallySimulatable :=
  ⟨IsChunked.uniform,IsUniformlyLocallySimulatable.unary_chunked⟩

end CellularAutomata.Advice
