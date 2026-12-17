import CellularAutomata.proofs.uniform_local.unlifted.clock
import CellularAutomata.proofs.uniform_local.unlifted.return

/-!
Take the echoes at multiples of three. This drops precisely the
inter-band jumps, whose first pulse is `3^e - 1`.
-/

namespace CellularAutomata.UniformLocal.Unlifted

def Window (n r t : ℕ) := Due Pulse n r t ∧ n%3 = 0

private theorem three_pos (e : ℕ) : 0 < 3^e := by positivity

private theorem multiple {e : ℕ} (pos : 0 < e) : 3^e%3 = 0 := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [pow_succ]
  omega

private theorem consecutive {i e r t : ℕ} (lt : i+1 < e)
    (left : r+3^(i+1) = 3^e) (right : t+3^i = 3^e) :
    Consecutive Pulse r t := by
  have inc := Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.lt_succ_self i)
  refine ⟨⟨e,i+1,lt,left⟩,⟨e,i,by omega,right⟩,by omega,?_⟩
  rintro j lo hi ⟨a,b,ba,hj⟩
  have before := Nat.pow_le_pow_right (n := 3) (by decide) lt
  have after := Nat.pow_le_pow_right (n := 3) (by decide) ba
  rw [pow_succ] at before after
  rcases lt_trichotomy a e with l|rfl|g
  · have := Nat.pow_le_pow_right (n := 3) (by decide) l
    rw [pow_succ] at this
    omega
  · rcases le_or_gt b i with l|g
    · have := Nat.pow_le_pow_right (n := 3) (by decide) l
      omega
    · have := Nat.pow_le_pow_right (n := 3) (by decide) g
      omega
  · have := Nat.pow_le_pow_right (n := 3) (by decide) g
    rw [pow_succ] at this
    omega

theorem window {i e : ℕ} (lt : i+1 < e) :
    Window (3^e+3^(i+1)) (3^e-3^(i+1)) (3^e-3^i) := by
  have hi := Nat.pow_lt_pow_right (by decide : 1 < 3) lt
  have lo := Nat.pow_lt_pow_right (by decide : 1 < 3) (show i < e by omega)
  refine ⟨⟨consecutive lt (by omega) (by omega),?_⟩,?_⟩
  · rw [pow_succ] at hi ⊢
    omega
  · have := multiple (e := e) (by omega)
    rw [pow_succ]
    omega

namespace Window

variable {n r t s u : ℕ}

theorem shape (h : Window n r t) :
    ∃ e i : ℕ, i+1 < e ∧ r+3^(i+1) = 3^e ∧ t+3^i = 3^e ∧ n = 3^e+3^(i+1) := by
  obtain ⟨⟨pair,eq⟩,phase⟩ := h
  obtain ⟨e,(_|i),lt,hleft⟩ := pair.left
  · have := multiple lt
    have := pair.lt
    rw [pow_zero] at hleft
    omega
  have low := Nat.pow_lt_pow_right (by decide : 1 < 3) (show i < e by omega)
  let v := 3^e-3^i
  have right : v+3^i = 3^e := Nat.sub_add_cancel low.le
  have alt := consecutive lt hleft right
  have same : t = v := by
    rcases lt_trichotomy t v with l|e|g
    · exact (alt.gap _ pair.lt l pair.right).elim
    · exact e
    · exact (pair.gap _ alt.lt g alt.right).elim
  refine ⟨e,i,lt,hleft,same ▸ right,?_⟩
  rw [pow_succ] at hleft ⊢
  omega

private theorem band {e i : ℕ} (lt : i < e) (size : n = 3^e + 3^i) :
    3^e ≤ n ∧ n < 3^(e+1) := by
  have := Nat.pow_lt_pow_right (by decide : 1 < 3) lt
  rw [size,pow_succ]
  exact ⟨Nat.le_add_right ..,by omega⟩

theorem unique (h : Window n r t) (k : Window n s u) : r = s ∧ t = u := by
  obtain ⟨e,i,lt,left,right,length⟩ := h.shape
  obtain ⟨a,j,lt',first,second,size⟩ := k.shape
  have top := band lt length
  have bot := band lt' size
  have same : a = e := by
    rcases lt_trichotomy a e with l|rfl|g
    · exact (bot.2.not_ge ((Nat.pow_le_pow_right (by decide) l).trans top.1)).elim
    · rfl
    · exact (top.2.not_ge ((Nat.pow_le_pow_right (by decide) g).trans bot.1)).elim
  subst a
  rw [pow_succ] at length size left first
  omega

private theorem six (m : ℕ) (pos : 0 < m) (even : m%2 = 0) (div : m%3 = 0) :
    ∃ b, 0 < b ∧ m = 6*b := ⟨m/6,by omega,by omega⟩

theorem aligned (h : Window n r t) : ∃ b, 0 < b ∧ n = 6*b := by
  obtain ⟨e,i,_,_,_,size⟩ := h.shape
  have odd (j : ℕ) : 3^j%2 = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ];omega
  apply six _ (by rw [size];exact Nat.add_pos_left (three_pos e) _) _ h.2
  rw [size,Nat.add_mod,odd,odd]

theorem times (h : Window n r t) : r < t ∧ t < n ∧ r + 3*(t-r) = n := by
  obtain ⟨⟨pair,eq⟩,_⟩ := h
  have := pair.lt
  omega

end Window
end CellularAutomata.UniformLocal.Unlifted
