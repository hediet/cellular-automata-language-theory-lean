import CellularAutomata.proofs.uniform_local.pace.queries
import CellularAutomata.proofs.advice_theory.chunks.pair_reader

/-!
# Recovery by width of actual histories

Select registers locally and frames by an RT-closed track. On each
input prefix we only bound the number of distinct intact histories
offered there. The enumeration need not be computable or consistent
across cuts. Compare two marked positions on *each same history*, then
use the position-comparison decoder.
-/

namespace CellularAutomata.UniformLocal.Diagonal.History

open CellAutomaton MenuTests PairMenu
open Motion (arrival)

variable {α β : Type} [Alphabet α] [Alphabet β] (T : Table (Option α) (Option β))
    (C : Selector T) (G : Advice α Bool)

def Offered (w : Word α) (h : Line T) :=
  h = (fun _ => blank T) ∨
    ∃ r, (G w)[r]? = some true ∧ Shown T C w r h

def FiniteWidth :=
  ∃ (I : Type) (_ : Fintype I) (bank : Word α → I → Line T),
    ∀ w h, Offered T C G w h ↔ ∃ i, bank w i = h

def Supported (w : Word α) (h : Line T) :=
  ∀ u, u <+: w → ∃ g, Offered T C G u g ∧ ∀ j ≤ u.length, h j = g j

def Catches (A : Advice α β) :=
  ∀ w, w ≠ [] → ∃ t p i, arrival t p < w.length ∧
    ((T.run w t p).2 i).close = root (A w) ∧ Supported T C G w (line T w t p i)

private def pair (x : Marked α) := (x.1,fun b : Bool => if b then x.2.1 else x.2.2)

omit [Alphabet α] in
private theorem paired (w : Word α) (i j : ℕ) :
    (mark w i j).map pair = marked w (fun b : Bool => if b then i else j) := by
  apply List.ext_getElem (by simp [mark,marker_list_len,marked])
  intro r _ _
  simp only [List.getElem_map,mark,marker_list,List.getElem_zip,List.getElem_range,
    marked,pair,Prod.mk.injEq,true_and]
  funext b
  cases b <;> rfl

set_option synthInstance.maxSize 1024

private theorem different (cl : G.rt_closed) :
    ∃ P : Word (Marked α) → Prop, Test P ∧ ∀ w i j,
      P (mark w i j) ↔ ∃ h, Offered T C G w h ∧ h i ≠ h j := by
  obtain ⟨M,obs⟩ := observe T C Bool
  let D : CArtTransducer (Marked α) (Finset (Bool → Chunk T)) := M.map_embed (Option.map pair)
  let g := G.lift (Prod.fst : Marked α → α)
  have gate : g.rt_closed := by
    intro σ _ f
    rw [show g.lift f = G.lift (Prod.fst ∘ f) from advice_eq_iff (by
      funext w;simp [g,Advice.lift])]
    exact cl _ _
  let bad := fun x : Bool × Finset (Bool → Chunk T) =>
    x.1 && decide (∃ y ∈ x.2, y true ≠ y false)
  have check := (Test.marked bad).read
    (Advice.rt_closed_zip g D.advice gate (cart_is_rt_closed D))
  refine ⟨_,check,fun w i j => ?_⟩
  have raw : (mark w i j).map Prod.fst = w := List.map_fst_zip (by simp [marker_list_len])
  have trace : D.advice (mark w i j) = (List.range w.length).map
      (M.trace (marked w (fun b : Bool => if b then i else j))) := by
    change (M.map_embed (Option.map pair)).trace_rt (mark w i j) = _
    rw [map_embed_trace_rt,paired,trace_rt]
    simp [marked]
  rw [Advice.zip_apply,trace,show g (mark w i j) = G w by simp [g,Advice.lift,raw]]
  simp only [List.exists_mem_iff_getElem,List.getElem_zip,
    List.getElem_map,List.getElem_range,bad,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨r,hr,on,y,mem,diff⟩
    have lt : r < w.length := by simpa using hr
    obtain ⟨h,showing,rfl⟩ := (obs w _ r lt y).mp mem
    exact ⟨h,.inr ⟨r,by rw [List.getElem?_eq_getElem (by simp;omega),on],showing⟩,diff⟩
  · rintro ⟨h,rfl|⟨r,on,showing⟩,diff⟩
    · exact (diff rfl).elim
    obtain ⟨hr,active⟩ := List.getElem?_eq_some_iff.mp on
    have lt : r < w.length := by simpa using hr
    refine ⟨r,by simpa using lt,active,_,(obs w _ r lt _).mpr ⟨h,showing,rfl⟩,diff⟩

omit [Alphabet α] in
private theorem presence (w : Word α) (i j : ℕ) (hi : i ≤ w.length) (hj : j ≤ w.length) :
    ((∃ x ∈ mark w i j, x.2.1 = true) ↔ (∃ x ∈ mark w i j, x.2.2 = true)) ↔
      (i = 0 ↔ j = 0) := by
  have pos (k : ℕ) (hk : k ≤ w.length) : (∃ r, ∃ _ : r < w.length, r+1 = k) ↔ k ≠ 0 :=
    ⟨by rintro ⟨r,_,rfl⟩;omega,fun h => ⟨k-1,by omega,by omega⟩⟩
  simp only [List.exists_mem_iff_getElem,mark,marker_list,
    List.getElem_zip,List.getElem_map,List.getElem_range,beq_iff_eq,
    List.length_zip,List.length_map,List.length_range,min_self,pos i hi,pos j hj]
  tauto

theorem comparison (cl : G.rt_closed) :
    ∃ L ∈ ℒ (CA_rt (Marked α)), ∀ w i, i ≤ w.length → ∀ j ≤ w.length,
      mark w i j ∈ L ↔ (i = 0 ↔ j = 0) ∧ ∀ h, Offered T C G w h → h i = h j := by
  obtain ⟨P,test,ok⟩ := different T C G cl
  let a := Test.marked fun x : Marked α => x.2.1
  let b := Test.marked fun x : Marked α => x.2.2
  refine ⟨_,Test.iff_rt.mp (((a.neg.disj b).conj (b.neg.disj a)).conj test.neg),?_⟩
  intro w i hi j hj
  rw [Set.mem_ofPred_eq,ok,← presence w i j hi hj]
  have both (a b : Prop) : ((¬a ∨ b) ∧ (¬b ∨ a)) ↔ (a ↔ b) := by tauto
  exact and_congr (both _ _) (by push Not;rfl)

variable {T C G} {A : Advice α β}

theorem Catches.width (ok : Catches T C G A) (cl : G.rt_closed) (few : FiniteWidth T C G)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) :
    A.IsChunkedAt (2*budget T) := by
  classical
  obtain ⟨I,fin,bank,enum⟩ := few
  obtain ⟨L,rt,compare⟩ := comparison T C G cl
  apply Advice.HasPairMenuAt.chunked _ graph
  let color := fun w (j : ℕ) => (decide (j = 0),fun i => bank w i j)
  refine ⟨L,rt,⟨Bool × (I → Chunk T),inferInstance,color,?_⟩,?_⟩
  · intro w i hi j hj
    rw [compare w i hi j hj]
    simp only [color,Prod.mk.injEq,decide_eq_decide,funext_iff]
    constructor
    · exact fun h => ⟨h.1,fun k => h.2 _ ((enum _ _).mpr ⟨k,rfl⟩)⟩
    · refine fun h => ⟨h.1,fun g mem => ?_⟩
      obtain ⟨k,rfl⟩ := (enum w g).mp mem
      exact h.2 k
  intro w
  by_cases ne : w = []
  · subst w
    refine ⟨[],rfl,by simp,?_⟩
    intro u sub i hi j hj _
    have := sub.length_le
    rw [show i = j by rw [List.length_nil] at this;omega]
  obtain ⟨t,p,i,inside,term,serve⟩ := ok w ne
  let f := fun x : Chunk T => (⟨unpack x,length_unpack x⟩ : Advice.MenuLinks.Piece β (2*budget T))
  let h := line T w t p i
  let v := (blocks T w.length h).map f
  have hit : Stored T w t p i (A w) := ⟨_,term,by omega⟩
  refine ⟨v,by simp [v],?_,?_⟩
  · unfold v
    rw [List.flatMap_map]
    exact (spells T inside hit).2 _ ((frame_bounds ..).1.trans_lt inside)
  intro u sub a ha b hb agree
  obtain ⟨g,valid,eq⟩ := serve u sub
  obtain ⟨zero,same⟩ := (compare u a ha b hb).mp agree
  have e : h a = h b := (eq _ ha).trans ((same g valid).trans (eq _ hb).symm)
  have le := sub.length_le
  cases a <;> cases b
  · rfl
  · simp at zero
  · simp at zero
  · simp [v,value,blocks,show _ < w.length from lt_of_lt_of_le ha le,
      show _ < w.length from lt_of_lt_of_le hb le,e]

theorem Catches.chunked (ok : Catches T C G A) (cl : G.rt_closed) (few : FiniteWidth T C G)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunked :=
  (ok.width cl few graph).chunked

end CellularAutomata.UniformLocal.Diagonal.History
