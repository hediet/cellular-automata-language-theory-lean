import CellularAutomata.proofs.advice_theory.fuel.tape
import CellularAutomata.proofs.advice_theory.fuel.characterization
import CellularAutomata.proofs.advice_theory.fuel.graph

/-!
# Exact power of a revisable output tape

For the converse, two input ones suffice. The first one ends the program
header. The second selects the column to read; padding it with zeros gives
a primitive recursive sequence of guesses. This uses only weak closure.
-/

namespace CellularAutomata.Fuel

open Fractional Encodable

variable {A : Advice Bool Bool} {g : ℕ → ℕ → Bool}

def Presents (A : Advice Bool Bool) (e : ℕ) (g : ℕ → ℕ → Bool) : Prop :=
  ∀ x i, Settles A (Nat.pair e x) i (g x i)

theorem IsUniversalTape.presents (univ : IsUniversalTape A) (hg : LimitComputable g) :
    ∃ e, Presents A e g := by
  obtain ⟨h,hc,hs⟩ := hg
  obtain ⟨e,_,he⟩ := univ h hc
  exact ⟨e,fun x i => he x i _ (hs x i)⟩

private def approx (C : CA_rt Bool) (e : ℕ) (z : ℕ × ℕ × ℕ) :=
  C.accepts (trial (Nat.pair e z.1) z.2.1 z.2.2)

private theorem approx_primrec (C : CA_rt Bool) (e : ℕ) : Primrec (approx C e) :=
  C.primrec_accepts.comp (query_primrec.comp (Primrec₂.natPair.comp (.const e) .fst)
    (query_primrec.comp (Primrec.fst.comp .snd) (zeros_primrec.comp (Primrec.snd.comp .snd))))

theorem Presents.limitComputable {e : ℕ} (h : Presents A e g) (cl : A.weak_rt_closed) :
    LimitComputable g := by
  refine ⟨_,(approx_primrec (reader cl) e).to_comp,?_⟩
  intro x i
  obtain ⟨N,hN⟩ := h x i
  refine ⟨N,fun t ht => Bool.eq_iff_iff.mpr ?_⟩
  rw [approx,reader_iff,hN _ (by simp [trial]) (by simp [trial]; omega),Option.some_inj]

/-- Even choosing a different weakly RT-closed advice for every matrix
cannot realize more limits than one universal tape. -/
theorem limit_iff_weak (g : ℕ → ℕ → Bool) :
    LimitComputable g ↔ ∃ B : Advice Bool Bool, Nonempty B.weak_rt_closed ∧ ∃ e, Presents B e g := by
  constructor
  · intro hg
    obtain ⟨B,univ,_,_,uniform⟩ := universal_tape ⟨1,2,4,by decide,by decide⟩
    exact ⟨B,⟨uniform.toNatural.weak_rt_closed⟩,univ.presents hg⟩
  · rintro ⟨_,⟨cl⟩,_,h⟩
    exact h.limitComputable cl

theorem IsUniversalTape.limit_iff (univ : IsUniversalTape A) (cl : A.weak_rt_closed)
    (g : ℕ → ℕ → Bool) : LimitComputable g ↔ ∃ e, Presents A e g :=
  ⟨univ.presents,fun ⟨_,h⟩ => h.limitComputable cl⟩

/-- Simultaneous correctness on an arbitrary finite window, with the
same length threshold for every suffix. -/
theorem settled_window {r n : ℕ} {v : Fin n → Bool}
    (h : ∀ j, Settles A r j.val (v j)) :
    ∃ N, ∀ w : Word Bool, w.idxOf true = r → N ≤ w.length →
      ((A w).drop (r+1)).take n = List.ofFn v := by
  unfold Settles SettlesAt at h
  choose N hN using h
  refine ⟨Finset.univ.sup N,?_⟩
  intro w hr hl
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [List.getElem?_take_of_lt hi,List.getElem?_drop,List.getElem?_ofFn,dite_eq_left hi]
    exact hN ⟨i,hi⟩ w hr ((Finset.le_sup (Finset.mem_univ _)).trans hl)
  · simp [hi]

/-- Simulate an entire computable binary output word, of arbitrary
input-dependent length. The input is coded in unary, and the result is
eventual: this is a padding theorem, not an unpadded speedup. -/
theorem IsUniversalTape.padded {α : Type} [Primcodable α] (univ : IsUniversalTape A)
    {G : Word α → Word Bool} (hg : Computable G) :
    ∃ e, ∀ u, ∃ N, ∀ w : Word Bool, w.idxOf true = Nat.pair e (encode u) → N ≤ w.length →
      ((A w).drop (Nat.pair e (encode u)+1)).take (G u).length = G u := by
  let input := fun z : ℕ × ℕ × ℕ => (decode (α := Word α) z.1).getD []
  have read : Primrec input := Primrec.option_getD.comp (Primrec.decode.comp .fst) (.const [])
  have hc : Computable fun z : ℕ × ℕ × ℕ => (G (input z)).getD z.2.1 false :=
    (Primrec.list_getD false).to_comp.comp (hg.comp read.to_comp) (Computable.fst.comp .snd)
  obtain ⟨e,_,he⟩ := univ _ hc
  refine ⟨e,fun u => ?_⟩
  have bit (j : Fin (G u).length) : Settles A (Nat.pair e (encode u)) j.val ((G u).get j) := by
    apply he
    refine ⟨0,fun _ _ => ?_⟩
    simp [input,List.getD_eq_getElem?_getD,j.isLt]
  simpa using settled_window bit

theorem IsUniversalTape.simulates_closed {α : Type} [Alphabet α] [Primcodable α]
    (univ : IsUniversalTape A) (B : Advice α Bool) (cl : B.rt_closed) :
    ∃ e, ∀ u, ∃ N, ∀ w : Word Bool, w.idxOf true = Nat.pair e (encode u) → N ≤ w.length →
      ((A w).drop (Nat.pair e (encode u)+1)).take u.length = B u := by
  simpa using univ.padded (B.primrec_of_rt_closed cl).to_comp

end CellularAutomata.Fuel
