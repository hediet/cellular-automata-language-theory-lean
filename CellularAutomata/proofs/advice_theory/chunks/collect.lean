import CellularAutomata.proofs.advice_theory.chunks.stops

/-! # Compacting a sparse stream of packets

Every packet keeps moving left. Position zero takes the first, and
position `p+1` opens as soon as `p` has taken its own. Spacing by two
is enough even when there is no spare tick between successive captures.
-/

namespace CellularAutomata.Chunks

open CellAutomaton

variable {α β Γ : Type} {q : ℕ}

def pulse (C : CArtTransducer α (Option β)) : CArtTransducer α (Option β) where
  Q := C.Q × Bool
  embed x := (C.embed x,false)
  δ l c r := (C.δ l.1 c.1 r.1,(C.project c.1).isSome)
  project x := if x.2 then none else C.project x.1

private theorem base (C : CArtTransducer α (Option β)) (v : Word α) (t : ℕ) (j : ℤ) :
    ((pulse C).nextt v t j).1 = C.nextt v t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    change C.δ _ _ _ = _
    rw [ih,ih,ih]

theorem pulse_none (C : CArtTransducer α (Option β)) (v : Word α) (p : ℤ) (t : ℕ)
    (h : C.comp v t p = none) : (pulse C).comp v t p = none := by
  change (if ((pulse C).nextt v t p).2 then none
    else C.project ((pulse C).nextt v t p).1) = _
  rw [base,← comp_apply,h,ite_self]

theorem pulse_at (C : CArtTransducer α (Option β)) (v : Word α) (p : ℤ) (b : β)
    (u : ℕ) (held : ∀ t, C.comp v t p = if u ≤ t then some b else none) (t : ℕ) :
    (pulse C).comp v t p = if t = u then some b else none := by
  change (if ((pulse C).nextt v t p).2 then none
    else C.project ((pulse C).nextt v t p).1) = _
  rw [base]
  change (if ((pulse C).nextt v t p).2 then none else C.comp v t p) = _
  rw [held]
  cases t with
  | zero =>
    change (if false then _ else _) = _
    simp [eq_comm]
  | succ t =>
    rw [nextt_succ,next_apply]
    change (if (C.project ((pulse C).nextt v t p).1).isSome then _ else _) = _
    rw [base]
    change (if (C.comp v t p).isSome then _ else _) = _
    rw [held]
    split_ifs <;> simp_all <;> omega

section Collect

variable [Alphabet β]

def collect (β : Type) [Alphabet β] : CArtTransducer (Option β) (Option β) where
  Q := Bool × Option β × Option β
  embed x := (x.isSome,x.join,none)
  δ l c r :=
    (c.1,r.2.1,c.2.2.or (if !l.1 || l.2.2.isSome then c.2.1 else none))
  project c := c.2.2

private def gate (v : Word (Option β)) (t p : ℕ) :=
  let l := (collect β).nextt v t ((p:ℤ)-1)
  !l.1 || l.2.2.isSome

private theorem tracks (v : Word (Option β)) (t : ℕ) (p : ℤ) :
    ((collect β).nextt v t p).1 = (word_to_config v p).isSome ∧
    ((collect β).nextt v t p).2.1 = (word_to_config v (p+t)).join := by
  induction t generalizing p with
  | zero => rw [Nat.cast_zero,add_zero]; exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [nextt_succ,next_apply]
    exact ⟨(ih _).1,(ih (p+1)).2.trans (by rw [show p+1+t = p+↑(t+1 : ℕ) by omega])⟩

theorem config_at (v : Word α) (j : ℕ) : word_to_config v j = v[j]? := by
  by_cases h : j < v.length
  · rw [word_to_config_natcast_eq h,List.getElem?_eq_getElem h]
  · rw [word_to_config_apply,dite_eq_right (by omega),List.getElem?_eq_none (by omega)]

private theorem advance (v : Word (Option β)) (t p : ℕ) :
    (collect β).comp v (t+1) p = ((collect β).comp v t p).or
      (if gate v t p then v[p+t]?.join else none) := by
  have move := (tracks v t p).2
  rw [← Nat.cast_add,config_at] at move
  rw [comp_apply,nextt_succ,next_apply]
  change ((collect β).comp v t p).or
    (if gate v t p then ((collect β).nextt v t p).2.1 else none) = _
  rw [move]

end Collect

variable [Alphabet Γ] {v : Word (Option (Packet q Γ))} {y : Word Γ}

private theorem capture (s : Train v y) (p : ℕ) (hp : q*p < y.length)
    (enabled : ∀ t, gate v t p = true ↔ ∀ r, p = r+1 → s.pos r + 2 ≤ p+t) (t : ℕ) :
    (collect _).comp v t p =
      if s.pos p < p+t then some (block q y (q*p)) else none := by
  induction t with
  | zero => rw [ite_eq_right (by have := s.inside p hp;omega)]; rfl
  | succ t ih =>
    rw [advance,ih]
    rcases lt_trichotomy (s.pos p) (p+t) with past|now|later
    · rw [ite_eq_left past,ite_eq_left (by omega : s.pos p < p+(t+1))];rfl
    · have on : gate v t p = true := (enabled _).mpr (by
        rintro r rfl
        rw [← now]
        exact s.gap r hp)
      rw [ite_eq_right (by omega),ite_eq_left on,← now,s.here p hp,ite_eq_left (by omega)];rfl
    · rw [ite_eq_right (by omega),ite_eq_right (by omega : ¬s.pos p < p+(t+1))]
      split
      next on =>
        rw [s.clear p hp _ later (fun r eq => by have := (enabled _).mp on r eq;omega)]
        rfl
      · rfl

theorem Train.collected (s : Train v y) (p : ℕ) (hp : q*p < y.length) :
    ∀ t, (collect _).comp v t p =
      if s.pos p < p+t then some (block q y (q*p)) else none := by
  induction p with
  | zero =>
    apply capture s 0 hp
    intro t
    simp only [gate,(tracks v t _).1]
    simp [word_to_config]
  | succ p ih =>
    apply capture s (p+1) hp
    intro t
    have prev := (Nat.mul_le_mul_left q (Nat.le_succ p)).trans_lt hp
    have inside := s.inside p prev
    rw [gate,show (↑(p+1:ℕ):ℤ)-1 = p by omega]
    simp only [(tracks v t _).1,word_to_config_natcast_eq (show p < v.length by omega),
      Option.isSome_some,Bool.not_true,Bool.false_or]
    change ((collect (Packet q Γ)).comp v t p).isSome = true ↔ _
    rw [ih prev t]
    split <;> simp <;> omega

private theorem silent (p : ℕ)
    (closed : ∀ t, p+1+t < v.length → v[p+1+t]?.join ≠ none →
      (collect (Packet q Γ)).comp v t p = none) (t : ℕ) :
    (collect (Packet q Γ)).comp v t (↑(p+1:ℕ)) = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [advance,ih]
    by_cases off : v[p+1+t]?.join = none
    · rw [off,ite_self];rfl
    have seen : p+1+t < v.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at off
      exact off rfl
    rw [gate,show (↑(p+1:ℕ):ℤ)-1 = p by omega]
    simp only [(tracks v t _).1,word_to_config_natcast_eq (show p < v.length by omega),
      Option.isSome_some,Bool.not_true,Bool.false_or]
    change none.or (if ((collect (Packet q Γ)).comp v t p).isSome then _ else _) = _
    rw [closed t seen off]
    rfl

theorem Train.after_last (s : Train v y) {b : ℕ} (last : s.pos b + 1 = v.length)
    (hit : q*b < y.length) (p : ℕ) (past : b < p) (t : ℕ) :
    (collect (Packet q Γ)).comp v t p = none := by
  induction p, past using Nat.le_induction generalizing t with
  | base =>
    exact silent b (fun u hu _ => by rw [s.collected b hit,ite_eq_right (by omega)]) t
  | succ p _ ih => exact silent p (fun u _ _ => ih u) t

/-- No extra packet is collected, even if there is a silent suffix or
the whole expansion is empty. -/
theorem Train.exhausted (s : Train v y)
    (only : ∀ j, v[j]?.join ≠ none → ∃ r, q*r < y.length ∧ s.pos r = j)
    (p : ℕ) (past : y.length ≤ q*p) (t : ℕ) :
    (collect (Packet q Γ)).comp v t p = none := by
  have early (r p : ℕ) (le : r ≤ p) (hit : q*p < y.length) : s.pos r ≤ s.pos p := by
    induction p, le using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      exact (ih ((Nat.mul_le_mul_left q (Nat.le_succ i)).trans_lt hit)).trans
        (le_trans (Nat.le_add_right ..) (s.gap i hit))
  induction p generalizing t with
  | zero =>
    induction t with
    | zero => rfl
    | succ t ih =>
      have off : v[0+t]?.join = none := by
        by_contra h
        obtain ⟨r,hr,_⟩ := only _ h
        rw [Nat.mul_zero] at past;omega
      rw [advance,ih,off,ite_self];rfl
  | succ p ih =>
    apply silent
    intro u _ hu
    by_cases hit : q*p < y.length
    · obtain ⟨r,hr,eq⟩ := only _ hu
      have le : r ≤ p := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hr.trans_le past))
      have := early r p le hit
      rw [s.collected p hit,ite_eq_right (by omega)]
    · exact ih (by omega) u

end CellularAutomata.Chunks
