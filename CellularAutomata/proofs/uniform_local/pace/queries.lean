import CellularAutomata.proofs.uniform_local.pace.history
import CellularAutomata.proofs.uniform_local.pace.sweep

/-!
# Querying several positions on the same history

For any finite number of marks, report the set of answer tuples from
the selected registers of the current frame. The selector runs on the
raw input, without the marks. In particular a different register may
not answer each component of a tuple.
-/

namespace CellularAutomata.UniformLocal.Diagonal.History

open CellAutomaton
open Flat (near)
open Motion (move)

variable {α β I : Type} [Alphabet α] [Alphabet β]
    (T : Table (Option α) (Option β))

abbrev Selector := CArtTransducer α (T.Slot → Bool)

variable (C : Selector T)

def Shown (w : Word α) (r : ℕ) (h : Line T) :=
  ∃ t p i, frame t p = r ∧ C.comp w t p i = true ∧ line T w t p i = h

def marks (j : I → ℕ) (r : ℕ) : I → Bool := fun i => r+1 == j i

def marked (w : Word α) (j : I → ℕ) :=
  w ⨂ (List.range w.length).map (marks j)

private abbrev Row (I : Type) := memory T (budget T) (I → Chunk T)

private def values (a : (I → Bool) × C.Q × Row T I) (k : T.Slot) : I → Chunk T :=
  let e := finish (a.2.2.2.2 k)
  fun i => if a.1 i then e.2 else e.1.elim (blank T) fun x => x.2 i

private def survey (I : Type) [Alphabet I] :
    Sweep α (I → Bool) (C.Q × Row T I) (I → Chunk T) where
  start a := (C.embed a,init T _ a)
  step l m r := (C.δ l.2.1 m.2.1 r.2.1,
    update T (fun d => (near l m r d).2.2) (fun d => values T C (near l m r d)))
  emit a := (Finset.univ.filter (fun k => C.project a.2.1 k)).image (values T C a)

private def state (w : Word α) (j : I → ℕ) (t : ℕ) (p : ℤ) : C.Q × Row T I :=
  (C.nextt w t p,project T (fun h i => h (j i)) (data T w t p))

private theorem queried (w : Word α) (j : I → ℕ) (t : ℕ) (p : ℤ) (k : T.Slot) :
    values T C (Sweep.atFrame (marks j) (state T C w j) t p) k =
      line T w t p k ∘ j := by
  let g := fun h : Line T => h ∘ j
  have eq : finish ((state T C w j t p).2.2.2 k) =
      rename (Prod.map id g) (command T w t p k) :=
    (relabel_finish (Prod.map id g) _).symm
  funext i
  simp only [values,Sweep.atFrame,eq,Function.comp_apply,line,write,marks,rename]
  cases (command T w t p k).1 <;> rfl

private theorem tick [Alphabet I] (w : Word α) (j : I → ℕ) (t : ℕ) (p : ℤ) :
    let z := Sweep.atFrame (marks j) (state T C w j) t
    state T C w j (t+1) p = (survey T C I).step (z (p-1)) (z p) (z (p+1)) := by
  intro z
  have atDir (d : Fin 3) : near (z (p-1)) (z p) (z (p+1)) d = z (p+move d) := by
    fin_cases d <;> simp [near,move,sub_eq_add_neg]
  refine Prod.ext ?_ ?_
  · exact congrFun (nextt_succ C ⦋w⦌ t) p
  change project T _ (data T w (t+1) p) =
    update T (fun d => (near (z (p-1)) (z p) (z (p+1)) d).2.2)
      (fun d => values T C (near (z (p-1)) (z p) (z (p+1)) d))
  rw [data,project_update]
  simp only [atDir]
  refine congrArg₂ (update T) rfl ?_
  funext d k
  exact (queried T C w j t (p+move d) k).symm

set_option synthInstance.maxSize 1024 in
theorem observe (I : Type) [Alphabet I] :
    ∃ M : CArtTransducer (α × (I → Bool)) (Finset (I → Chunk T)),
      ∀ w (j : I → ℕ) r, r < w.length → ∀ y,
        y ∈ M.trace (marked w j) r ↔ ∃ h, Shown T C w r h ∧ h ∘ j = y := by
  let _ : Alphabet (Row T I) := by unfold Row memory;infer_instance
  refine ⟨(survey T C I).machine,fun w j r inside y => ?_⟩
  have len : (marked w j).length = w.length := by simp [marked]
  have input (i) (hi : i < w.length) :
      (marked w j)[i]'(by omega) = (w[i],marks j i) := by simp [marked]
  have first (p) : state T C w j 0 p = (survey T C I).start (word_to_config w p) :=
    Prod.ext rfl (project_init T _ _)
  rw [(survey T C I).read _ _ len input first (tick T C w j) r inside]
  have here (t p) (eq : frame t p = r) :
      y ∈ (survey T C I).emit (marks j r,state T C w j t p) ↔
        ∃ k, C.comp w t p k = true ∧ line T w t p k ∘ j = y := by
    rw [← eq]
    change y ∈ (Finset.univ.filter (fun k => C.comp w t p k = true)).image
      (values T C (Sweep.atFrame (marks j) (state T C w j) t p)) ↔ _
    simp [queried]
  constructor
  · rintro ⟨t,p,eq,mem⟩
    obtain ⟨k,on,val⟩ := (here t p eq).mp mem
    exact ⟨_,⟨t,p,k,eq,on,rfl⟩,val⟩
  · rintro ⟨_,⟨t,p,k,eq,on,rfl⟩,val⟩
    exact ⟨t,p,eq,(here t p eq).mpr ⟨k,on,val⟩⟩

end CellularAutomata.UniformLocal.Diagonal.History
