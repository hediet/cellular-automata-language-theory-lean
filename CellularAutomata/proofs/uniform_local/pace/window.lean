import CellularAutomata.proofs.uniform_local.pace.charges

/-!
# Marked observations with a prepaid delay

For a long continuation, run the archive with `4*q` different delays
of the second mark. In a window of `d` ticks starting at the first mark
there are at least `3*q*d` readings, counting also any made in advance.
If at most `q*d` were made in advance, at least half the requested
readings can be found in the window. Its size need not be a positive
fraction of the input length.

Short continuations are tested exactly. Both list widths and the slope
are fixed before choosing `q`, even though the machines depend on it.
-/

namespace CellularAutomata.UniformLocal.Pace

open CellAutomaton

variable {α β I Y : Type} {A : Advice α β} {g c k q : ℕ}

namespace Votes

variable [Alphabet I] [Alphabet Y]

private theorem pool [NeZero g] (d n : ℕ) (v : ℕ → Fin g × I → Y) (y : Y) :
    (window d n v y).card = ∑ j : Fin g, (window d n (fun t i => v t (j,i)) y).card := by
  unfold window
  rw [← Finset.univ_product_univ]
  simp only [Finset.card_filter,Finset.sum_product]
  exact Finset.sum_comm

variable [Alphabet α] [Alphabet β] (F : I → Reader α β)

def bank (g : ℕ) [NeZero g] (D : CArtTransducer (α × β) Y) :
    CArtTransducer (α × Bool) (Fin g × I → Y) :=
  let C := ProdCA fun i => (F i).compile (marked D underlying first)
  (ProdCA fun j : Fin g => C.compose_trace_rt (color α j.val)).map_project
    fun r z => r z.1 z.2

variable {F}

private theorem one [NeZero g] (read : Archives (A.lift underlying) 2 c F)
    (D : CArtTransducer (α × β) Y) (p s : Word α) (pos : 0 < k) (le : k ≤ p.length)
    (j : Fin g) :
    let y := D.trace (A.retainInput (p ++ s)) (k-1)
    p.length-(k-1)-(g+c*s.length) ≤ (earlySites F (p.take (k-1)) j.val).card +
      (window (k-1) p.length (fun t i => (bank F g D).trace (mark p k) t (j,i)) y).card := by
  let x := tagged p k j.val
  let u := tagged s 0 0
  let lengths := Finset.Icc (k+j.val) (p.length-c*s.length)
  obtain ⟨sites,many,valid⟩ := read.slots x u (List.ne_nil_of_length_pos (by simp [x];omega))
    lengths (fun r hr => by
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hr
      simp [x,u];omega)
  apply le_trans (b := lengths.card) (by rw [Nat.card_Icc];omega)
  apply many.trans
  apply le_trans _ (Finset.card_union_le ..)
  apply Finset.card_le_card
  intro z hz
  obtain ⟨lt,r,hr,hit⟩ := valid z hz
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hr
  have tick : z.1 < p.length := by simpa [x] using lt
  by_cases before : z.1 < k-1
  · exact Finset.mem_union_left _ (early_hit F A p u before lo (by omega) hit)
  apply Finset.mem_union_right
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨le_of_not_gt before,tick⟩,Finset.mem_univ _⟩,?_⟩
  have vote := answer F (marked D underlying first) lt (by omega : 0 < r)
    (by simp [x,u];omega) hit
  rw [marked_at A _ _ _ _ pos (by omega) (by simp [x,u];omega)] at vote
  · simp only [x,u,List.map_append,tagged_raw] at vote
    simp only [bank,trace_of_map_project,Function.comp_apply,prod_trace]
    rw [trace_compose _ _ _ _ (by simpa),color_rt _ _ _ pos]
    exact vote
  rw [List.map_append,tagged_first,List.take_append_of_le_length (by rw [marker_list_len];omega),
    marker_list_take (by omega)]

theorem bank_mass [NeZero q] (read : Archives (A.lift underlying) 2 c F)
    (D : CArtTransducer (α × β) Y) (p s : Word α) (pos : 0 < k)
    (room : k+4*(4*q+c*s.length) ≤ p.length+1) (le : k ≤ p.length)
    (paid : charge F (p.take (k-1)) ≤ q*(p.length-(k-1))) :
    2*q*(p.length-(k-1)) ≤
      (window (k-1) p.length ((bank F (4*q) D).trace (mark p k))
        (D.trace (A.retainInput (p ++ s)) (k-1))).card := by
  let d := p.length-(k-1)
  let m := d-(4*q+c*s.length)
  have total := Finset.sum_le_sum (s := Finset.univ)
    (fun (j : Fin (4*q)) _ => one read D p s pos le j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Finset.sum_add_distrib] at total
  have lower : 3*(q*d) ≤ 4*q*m := by
    rw [mul_assoc,mul_left_comm 4,mul_left_comm 3]
    exact Nat.mul_le_mul_left q (by unfold m d;omega)
  rw [pool,mul_assoc]
  have upper := (colors_charge F (p.take (k-1)) (4*q)).trans paid
  have mass := lower.trans total
  unfold d at mass
  omega

end Votes

open Votes

def LocalLists (A : Advice α β) (C K : ℕ) (fee : Word α → ℕ) (q : ℕ) :=
  ∀ (Y : Type) [Alphabet Y] (D : CArtTransducer (α × β) Y),
    ∃ M : CArtTransducer (α × Bool) (Finset Y), ∀ (p : Word α) (k : ℕ),
      0 < k → k ≤ p.length →
      let answers := M.trace (mark p k) (p.length-1)
      answers.card ≤ K ∧ ∀ s : Word α, k+C*s.length ≤ p.length →
        (s.length ≤ 4*q ∨ fee (p.take (k-1)) ≤ q*(p.length-(k-1))) →
          D.trace (A.retainInput (p ++ s)) (k-1) ∈ answers

variable [Alphabet α] [Alphabet β]

theorem charged_lists (h : A.IsUniformlyLocallySimulatable) :
    ∃ C > 0, ∃ (K : ℕ) (I : Type) (_ : Alphabet I) (F : I → Reader α β),
      2*Fintype.card I ≤ K ∧ ∀ q > 0, LocalLists A C K (charge F) q := by
  have lifted : (A.lift underlying).IsUniformlyLocallySimulatable :=
    (letterwise_simulatable underlying).comp h
  obtain ⟨c,_,I,_,F,read⟩ := archive lifted 2
  obtain ⟨B,d,menu⟩ := h.closed_and_menu.2
  let C := d+4*(c+1)
  let K := B+2*Fintype.card I
  refine ⟨C,by unfold C;omega,K,I,inferInstance,F,by unfold K;omega,fun q hq Y _ D => ?_⟩
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨S,small⟩ := short_lists h.toRtClosed menu (4*q) Y D
  obtain ⟨V,votes⟩ := gated (2*q) 1 (by omega) (gate α) (bank F (4*q) D)
  refine ⟨(S ⨂ V).map_project fun z => z.1 ∪ z.2,fun p k pos le => ?_⟩
  have big := votes (mark p k) (k-1) (by simp;omega) (fun t _ => gate_at p pos le t)
  rw [length_mark,Fintype.card_prod,Fintype.card_fin,one_mul] at big
  have top := small p k pos le
  simp only [trace_of_map_project,Function.comp_apply,ca_zip_trac]
  refine ⟨(Finset.card_union_le ..).trans (Nat.add_le_add top.1 ?_),fun s room ok => ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q by omega)
    exact big.1.trans_eq (by ring)
  simp only [C,add_mul,mul_assoc,Nat.succ_mul] at room
  by_cases short : s.length ≤ 4*q
  · exact Finset.mem_union_left _ ((top.2 _).mpr ⟨s,short,by omega,rfl⟩)
  apply Finset.mem_union_right
  apply (big.2 _).mpr
  rw [one_mul]
  exact bank_mass read D p s pos (by omega) le (ok.resolve_left short)

/-- One charge schedule works for every continuation, precision and
observer. The list machine is given just the stem and first mark. -/
theorem local_lists (h : A.IsUniformlyLocallySimulatable) :
    ∃ C > 0, ∃ (K : ℕ) (fee : Word α → ℕ),
      (∀ p : Word α, ∑ i ∈ Finset.range p.length, fee (p.take i) ≤ K*p.length) ∧
      ∀ q > 0, LocalLists A C K fee q := by
  obtain ⟨C,pos,K,I,_,F,bound,lists⟩ := charged_lists h
  refine ⟨C,pos,K,charge F,fun p => ?_,lists⟩
  rw [mul_comm]
  exact (total_charge F p).trans (Nat.mul_le_mul_left _ (by omega))

end CellularAutomata.UniformLocal.Pace
