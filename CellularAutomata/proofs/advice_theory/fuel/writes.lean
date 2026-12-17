import CellularAutomata.proofs.advice_theory.fuel.advice

/-!
# A spatial output tape

Iteration `k` issues one write `(column, bit)`. The loop keeps its last
complete command visible during the next computation. Repeating that
write is harmless; exposing a half-computed address would not be.
-/

namespace CellularAutomata.Fuel.Writes

private def frame (r k : ℕ) (e : ℕ × Bool) : Row (Fin 4) :=
  let p := r+1+e.1
  ![r,k+1,p,bif e.2 then p else p+1]

variable (f : ℕ → ℕ → ℕ × Bool)

private def update (x : Row (Fin 4)) := frame (x 0) (x 1) (f (x 0) (x 1))

private theorem body (hf : Primrec₂ f) : Computes (update f) := by
  have arg (i : Fin 4) : Primrec fun x : Row (Fin 4) => x i :=
    Primrec.fin_app.comp .id (.const i)
  have cmd := hf.comp (arg 0) (arg 1)
  have addr := Primrec.nat_add.comp (Primrec.succ.comp (arg 0)) (Primrec.fst.comp cmd)
  apply Computes.parallel
  intro i
  apply Computes.primrec
  fin_cases i
  · exact arg 0
  · exact Primrec.succ.comp (arg 1)
  · exact addr
  · exact Primrec.cond (Primrec.snd.comp cmd) addr (Primrec.succ.comp addr)

private theorem orbit (r k : ℕ) :
    (update f)^[k+1] ![r,0,0,0] = frame r k (f r k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl

/-- A single CA implements all the writes, with no requirement that
the entire tape, or even any other column, ever stabilize. -/
theorem realize (hf : Primrec₂ f) :
    ∃ F : Advice Bool Bool, Nonempty F.IsRtAdvice ∧ ∀ (r i : ℕ) (b : Bool),
      (∃ k, (f r k).1 = i ∧ ∀ j ≥ k, (f r j).1 = i → (f r j).2 = b) →
      Settles F r i b := by
  obtain ⟨P,hP⟩ := body f hf
  let L := P.loop (fun _ => true)
  let U := L.unary 2
  let C := Skew.recorder U (L.out 3)
  let F : Advice Bool Bool := {
    f w := (List.range w.length).map fun p : ℕ => C.comp w (w.length-1) p }
  refine ⟨F,⟨C,fun _ => rfl⟩,?_⟩
  rintro r i b ⟨k,hit,safe⟩
  obtain ⟨m,atTime,later⟩ := P.loop_stream hP ![r,0,0,0] (k+1)
  have init : U.initial (fun _ => r) = L.initial ![r,0,0,0] :=
    L.unary_initial _ _ _ (by intro i; fin_cases i <;> rfl)
  let p := r+1+i
  refine ⟨p+3+2*m,?_⟩
  intro w start long
  rw [List.getElem?_eq_getElem (show r+1+i < (F w).length by rw [advice_len]; omega)]
  simp only [F,List.getElem_map,List.getElem_range,Option.some_inj]
  apply Skew.recorder_stable U (L.out 3) (List.ne_nil_of_length_pos (by omega))
    p m b _ _ _ (by omega)
  · rw [start,init]
    rw [orbit] at atTime
    exact (congrFun atTime 2).trans (congrArg (r+1+·) hit)
  · intro t ht
    rw [start,init]
    obtain ⟨_|j,hj,eq⟩ := later t ht
    · omega
    rw [orbit] at eq
    have addr := congrFun eq 2
    have val := congrFun eq 3
    change _ = r+1+(f r j).1 at addr
    change _ = bif (f r j).2 then r+1+(f r j).1 else r+1+(f r j).1+1 at val
    change (L.next^[t] (L.initial ![r,0,0,0])).2 (L.out 2) = p →
      decide ((L.next^[t] (L.initial ![r,0,0,0])).2 (L.out 3) = p) = b
    change (L.next^[t] (L.initial ![r,0,0,0])).2 (L.out 2) = _ at addr
    change (L.next^[t] (L.initial ![r,0,0,0])).2 (L.out 3) = _ at val
    rw [addr,val]
    intro e
    have same := safe j (by omega) (by omega)
    rw [same,e]
    cases b <;> simp

end CellularAutomata.Fuel.Writes
