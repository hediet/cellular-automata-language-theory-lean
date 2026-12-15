import CellularAutomata.proofs.conditional.strip
import CellularAutomata.proofs.conditional.lookup

/-!
# Two information bounds for arbitrary driven strips

The boundary has to distinguish every truth table. Independently, with
that boundary fixed, every early row must distinguish all streams with
the same final window. Neither argument restricts the encoding of states.
-/

namespace CellularAutomata.Separation.Strip

open Lookup

variable {D : CellAutomaton Bool Bool} {b N r : ℕ}

private theorem window_bit (stream : Fin r → Bool) (j : Fin r) (full : b+1 ≤ j.val)
    (i : ℕ) (inside : i ≤ b) :
    (Query.window (b+1) (List.ofFn stream) j.val)[i]?.getD false =
      stream ⟨j.val-1-i, by omega⟩ := by
  have len : ((List.ofFn stream).take j.val).length = j.val := by simp [j.isLt.le]
  rw [Query.window, List.getElem?_take, ite_eq_left (by omega), List.getElem?_reverse (by omega),
    len, List.getElem?_take, ite_eq_left (by omega), List.getElem?_ofFn, dite_eq_left (by omega)]
  rfl

/-! ## Temporal cut -/

/-- The last disagreement before a common tail *must* show up as an answer:
it is the oldest bit of a window whose other bits agree. -/
private theorem recover (f : Table b) (u v : Fin r → Bool)
    (tail : ∀ k : Fin r, r ≤ k.val+(b+1) → u k = v k)
    (answers : ∀ j : Fin r, b+1 ≤ j.val →
      test f (Query.window (b+1) (List.ofFn u) j.val) =
        test f (Query.window (b+1) (List.ofFn v) j.val)) :
    u = v := by
  by_contra different
  let diff := Finset.univ.filter (fun k => u k ≠ v k)
  obtain ⟨k, hd, last⟩ := Finset.exists_max_image diff Fin.val (by
    obtain ⟨k, ne⟩ := not_forall.mp (mt funext different)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩⟩)
  have ne := (Finset.mem_filter.mp hd).2
  have room := lt_of_not_ge (mt (tail k) ne)
  let j : Fin r := ⟨k.val+(b+1), room⟩
  have full : b+1 ≤ j.val := by simp [j]
  have recent : (fun i : Fin b => (Query.window (b+1) (List.ofFn u) j.val)[i.val]?.getD false) =
      (fun i : Fin b => (Query.window (b+1) (List.ofFn v) j.val)[i.val]?.getD false) := by
    funext i
    rw [window_bit u j full _ i.isLt.le, window_bit v j full _ i.isLt.le]
    by_contra h
    have later := last _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [j] at later
    omega
  have oldest := answers j full
  rw [test, test, recent, Bool.xor_right_inj, window_bit u j full b le_rfl,
    window_bit v j full b le_rfl] at oldest
  have index : (⟨j.val-1-b, by omega⟩ : Fin r) = k := by
    apply Fin.ext
    simp only [j]
    omega
  exact ne (by rwa [index] at oldest)

theorem row_separates {f : Table b} {wall : Trace (D.Q × D.Q)}
    (realizes : Realizes D wall N (b+1) (test f)) {t : ℕ} (early : t ≤ N+(b+1))
    {u v : Fin r → Bool} (tail : ∀ k : Fin r, r ≤ k.val+(b+1) → u k = v k)
    (same : row D.δ wall (D.embed ∘ u) t = row D.δ wall (D.embed ∘ v) t) :
    u = v := by
  apply recover f u v tail
  intro j full
  rw [← realizes u j full, ← realizes v j full, row_eq_later D.δ same
    (show t ≤ N+j.val by omega)]

/-- Any lossless intermediate encoding needs at least `n` bits on `n+b+1`
columns, at *each* tick through the first answer, even for a fixed table. -/
theorem row_capacity {f : Table b} {wall : Trace (D.Q × D.Q)}
    (realizes : Realizes D wall N (b+1) (test f)) {t : ℕ} (early : t ≤ N+(b+1))
    (n : ℕ) {Message : Type} [Fintype Message] (encode : (Fin n → Bool) → Message)
    (lossless : ∀ u v, encode u = encode v →
      row D.δ wall (D.embed ∘ Fin.append u (fun _ : Fin (b+1) => false)) t =
      row D.δ wall (D.embed ∘ Fin.append v (fun _ : Fin (b+1) => false)) t) :
    2^n ≤ Fintype.card Message := by
  have injective : Function.Injective encode := by
    intro u v same
    have equal := row_separates realizes early (u := Fin.append u (fun _ => false))
      (v := Fin.append v (fun _ => false)) (by
        intro k hk
        have right : k = Fin.natAdd n (⟨k.val-n, by omega⟩ : Fin (b+1)) := by
          apply Fin.ext
          simp only [Fin.val_natAdd]
          omega
        rw [right, Fin.append_right, Fin.append_right]) (lossless u v same)
    funext k
    simpa using congrFun equal (Fin.castAdd (b+1) k)
  simpa using Fintype.card_le_of_injective encode injective

/-! ## Boundary cut -/

private def probe (x : Fin b → Bool) (i : Fin (b+2)) : Bool :=
  if h : 0 < i.val ∧ i.val ≤ b then x ⟨b-i.val, by omega⟩ else false

private theorem probe_answer (f : Table b) (x : Fin b → Bool) :
    test f (Query.window (b+1) (List.ofFn (probe x)) (b+1)) = f x := by
  have get (i : ℕ) (hi : i ≤ b) :
      (Query.window (b+1) (List.ofFn (probe x)) (b+1))[i]?.getD false =
        probe x ⟨b-i, by omega⟩ :=
    window_bit (probe x) (Fin.last (b+1)) le_rfl i hi
  have recent : (fun i : Fin b =>
      (Query.window (b+1) (List.ofFn (probe x)) (b+1))[i.val]?.getD false) = x := by
    funext i
    rw [get _ i.isLt.le, probe, dite_eq_left (by simp)]
    congr 1
    apply Fin.ext
    show b-(b-i.val) = i.val
    omega
  rw [test, recent, get b le_rfl]
  simp [probe]

theorem wall_injective (supply : Table b → Trace (D.Q × D.Q))
    (all : ∀ f, Realizes D (supply f) N (b+1) (test f)) :
    Function.Injective (fun f (i : Fin (N+(b+2)/2)) => supply f i.val) := by
  intro f g same
  funext x
  let j := Fin.last (b+1)
  have agree := row_eq_of_wall_prefix D.δ (wall := supply f) (other := supply g)
    (n := N+(b+2)/2) (fun i hi => congrFun same ⟨i,hi⟩)
    (D.embed ∘ probe x) (N+j.val) j (by simp [j]; omega)
  calc
    f x = _ := (probe_answer f x).symm
    _ = _ := (all f (probe x) j le_rfl).symm
    _ = _ := congrArg D.project agree
    _ = _ := all g (probe x) j le_rfl
    _ = g x := probe_answer g x

/-- The useful part of the boundary must carry at least `2^b` bits. -/
theorem wall_capacity {q : ℕ} (bits : Fintype.card D.Q ≤ 2^q)
    (all : ∀ f : Table b, ∃ wall, Realizes D wall N (b+1) (test f)) :
    2^b ≤ (2*q)*(N+(b+2)/2) := by
  choose supply correct using all
  have count := Fintype.card_le_of_injective _ (wall_injective supply correct)
  simp only [Table, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at count
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^(2^b) ≤ _ := count
    _ ≤ (2^q * 2^q)^(N+(b+2)/2) := Nat.pow_le_pow_left (Nat.mul_le_mul bits bits) _
    _ = _ := by rw [← pow_add, ← two_mul, ← pow_mul]

theorem Universal.lookup (universal : Universal D) (b : ℕ) :
    ∀ f : Table b, ∃ wall,
      Realizes D wall (b+1+3*(5*2^b-3)+2) (b+1) (test f) := by
  intro f
  obtain ⟨wall, ok⟩ := universal (b+1) (program f) []
  have len : (program f).length = 5*2^b-3 := by have := size f; omega
  refine ⟨wall, ?_⟩
  intro r stream j full
  simpa only [List.length_nil, Nat.add_zero, len, List.append_nil, eval_program] using
    ok stream j full

end CellularAutomata.Separation.Strip
