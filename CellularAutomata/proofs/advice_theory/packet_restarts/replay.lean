import CellularAutomata.proofs.advice_theory.packet_restarts.regroup

/-!
# Local replay between an anchor and a right cone

The initial diagonal is steep: the right neighbour might not have
started when a cell takes its first step. Supply `Q+1` successive states
at every diagonal crossing. At the anchor itself supply the whole
vertical trace. Above these two boundaries the original rule suffices.
-/

namespace CellularAutomata.PacketRestarts.Replay

open CellAutomaton LocalHorizon MarkedPrefix

set_option synthInstance.maxSize 256

variable {α Γ : Type} {Q : ℕ} [NeZero Q] (C : Source α Γ Q)

abbrev Letter := (Fin (Q+1) → C.Q) × C.Q

def base (Q p : ℕ) := Q+(Q-1)*p

def start (Q : ℕ) := 2*Q

theorem base_cone (p : ℕ) : base Q p + p = Q+Q*p := by
  have := NeZero.pos Q
  rw [base,Nat.add_assoc,← Nat.succ_mul,show (Q-1).succ = Q by omega]

variable (hq : 16 ≤ Q)

private def raw (hq : 16 ≤ Q) (C : Source α Γ Q) :=
  Normalize.raw Q Q (le_trans (by decide : 2 ≤ 16) hq) (Letter C)

open Classical in
private noncomputable def seed (hq : 16 ≤ Q) (C : Source α Γ Q) :
    CArtTransducer (Letter C) (Option C.Q) :=
  let R := raw hq C
  (history Q R).map_project fun rows =>
    let value := fun j : Fin (Q+1) =>
      (R.project (rows ⟨Q-j.val,by omega⟩)).bind fun packet => (packet 0).map (·.1 j)
    if h : ∃ j, (value j).isSome then value h.choose else none

private theorem seed_at (v : Word (Letter C)) (p u : ℕ) (hp : Q*p < v.length) :
    (seed hq C).comp v (base Q p+u) p =
      if h : u ≤ Q then some (v[Q*p].1 ⟨u,by omega⟩) else none := by
  have ne := List.ne_nil_of_length_pos (by omega : 0 < v.length)
  let R := raw hq C
  let value := fun j : Fin (Q+1) =>
    (R.project ((history Q R).comp v (base Q p+u) p ⟨Q-j.val,by omega⟩)).bind
      fun packet => (packet 0).map (·.1 j)
  have at_j (j) : value j = if u = j.val then some (v[Q*p].1 j) else none := by
    unfold value
    rw [history_at,← comp_apply]
    unfold R raw
    rw [Normalize.raw_spec Q (by omega) le_rfl v ne]
    have eq : base Q p+u+(Q-j.val)-Q = Q+(Q-1)*p ↔ u = j.val := by
      unfold base
      omega
    simp only [eq]
    split
    · change (word_to_config v ((p:ℤ)*Q+0)).map (fun x => x.1 j) = _
      rw [show (p:ℤ)*Q+0 = ↑(Q*p : ℕ) by push_cast;ring,word_to_config_natcast_eq hp]
      rfl
    · rfl
  have ok (j) : (value j).isSome ↔ u = j.val := by rw [at_j]; split <;> simp_all
  rw [seed,comp_of_map_project]
  dsimp only
  split
  next h =>
    change value h.choose = _
    have eq := (ok _).mp h.choose_spec
    rw [at_j,ite_eq_left eq]
    split
    · rw [show h.choose = ⟨u,by omega⟩ from Fin.ext eq.symm]
    · omega
  next h =>
    split
    next hu => exact (h ⟨⟨u,by omega⟩,(ok _).mpr rfl⟩).elim
    · rfl

private def side (C : Source α Γ Q) : CArtTransducer (Letter C) C.Q :=
  let shift := LT.RawPack.stream (Letter C)
  (history (2*Q) shift).map_project fun row => ((shift.project (row 0)).getD default).2

private theorem side_at (v : Word (Letter C)) (t : ℕ) (ht : t-2*Q < v.length) :
    (side C).comp v t 0 = v[t-2*Q].2 := by
  rw [side,comp_of_map_project]
  let shift := LT.RawPack.stream (Letter C)
  change ((shift.project ((history (2*Q) shift).comp v t 0 0)).getD default).2 = _
  rw [history_at,← comp_apply,LT.RawPack.stream_comp,zero_add,Fin.val_zero]
  change ((word_to_config v (↑(t-2*Q : ℕ))).getD default).2 = _
  rw [word_to_config_natcast_eq ht]
  rfl

private noncomputable def control (hq : 16 ≤ Q) (C : Source α Γ Q) :=
  seed hq C ⨂ side C

private noncomputable def run (hq : 16 ≤ Q) (C : Source α Γ Q) :
    CArtTransducer (Letter C) (Option (Fin Q → Option Γ)) :=
  let T := control hq C
  { Q := T.Q × Option (Letter C) × C.Q
    embed x := (T.embed x,x,default)
    δ l m r :=
      let next := T.δ l.1 m.1 r.1
      let input := T.project next
      (next,m.2.1,if l.2.1.isNone && m.2.1.isSome then input.2
        else input.1.getD (C.δ l.2.2 m.2.2 r.2.2))
    project s := C.project s.2.2 }

private theorem controls (v : Word (Letter C)) (t : ℕ) (p : ℤ) :
    ((run hq C).nextt v t p).1 = (control hq C).nextt v t p ∧
    ((run hq C).nextt v t p).2.1 = word_to_config v p := by
  induction t generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    refine ⟨?_,(ih p).2⟩
    change (control hq C).δ _ _ _ = _
    rw [(ih _).1,(ih _).1,(ih _).1]

private theorem step (v : Word (Letter C)) (ne : v ≠ []) (t p : ℕ) :
    ((run hq C).nextt v (t+1) p).2.2 =
      if p = 0 then (side C).comp v (t+1) p
      else ((seed hq C).comp v (t+1) p).getD
        (C.δ ((run hq C).nextt v t ((p:ℤ)-1)).2.2
          ((run hq C).nextt v t p).2.2 ((run hq C).nextt v t ((p:ℤ)+1)).2.2) := by
  rw [nextt_succ,next_apply]
  let T := control hq C
  change (if _ then (T.project (T.δ _ _ _)).2 else (T.project (T.δ _ _ _)).1.getD _) = _
  unfold T
  simp only [(controls C hq v t _).1,(controls C hq v t _).2,← next_apply,← nextt_succ,
    ← comp_apply,control,ca_zip_comp,Skew.edge v ne,decide_eq_true_eq]

structure Boundary (w : Word α) (a κ : ℕ) (v : Word (Letter C)) : Prop where
  diagonal : ∀ p (hp : Q*p < v.length) (j : Fin (Q+1)),
    v[Q*p].1 j = C.nextt w (κ+(Q-1)*(a+p)+j.val-Q) (↑(a+p : ℕ))
  vertical : ∀ i (hi : i < v.length),
    v[i].2 = C.nextt w (κ+(Q-1)*a+i) a

variable {w : Word α} {a κ : ℕ} {v : Word (Letter C)}

private theorem state (data : Boundary C w a κ v) (hk : Q ≤ κ)
    (t p : ℕ) (lo : base Q p ≤ t) (left : p = 0 → 2*Q ≤ t) (hi : t+p < v.length) :
    ((run hq C).nextt v t p).2.2 =
      C.nextt w (κ+(Q-1)*a+t-2*Q) (↑(a+p : ℕ)) := by
  induction t generalizing p with
  | zero => unfold base at lo; omega
  | succ t ih =>
    have here := base_cone (Q := Q) p
    rw [step C hq v (List.ne_nil_of_length_pos (by omega))]
    split
    next zero =>
      subst p
      rw [Nat.cast_zero,side_at _ _ _ (by omega),data.vertical]
      rw [show κ+(Q-1)*a+(t+1-2*Q) = κ+(Q-1)*a+(t+1)-2*Q by have := left rfl; omega,
        Nat.add_zero a]
    next pos =>
      obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le lo
      rw [eq,seed_at C hq v p u (by omega)]
      split
      next hu =>
        rw [Option.getD_some,data.diagonal,Nat.mul_add]
        simp only [base]
        exact congrArg (fun u => C.nextt w u (↑(a+p : ℕ))) (by omega)
      next hu =>
        have prev := base_cone (Q := Q) (p-1)
        have after := base_cone (Q := Q) (p+1)
        rw [Nat.mul_sub,Nat.mul_one] at prev
        rw [Nat.mul_add_one] at after
        rw [Option.getD_none,← eq,show κ+(Q-1)*a+(t+1)-2*Q = κ+(Q-1)*a+t-2*Q+1 by omega,
          nextt_succ C,next_apply,
          show (p:ℤ)-1 = ↑(p-1 : ℕ) by omega,show (p:ℤ)+1 = ↑(p+1 : ℕ) by omega]
        have enough := Nat.le_mul_of_pos_right Q (show 0 < p by omega)
        rw [ih (p-1) (by omega) (by omega) (by omega),
          ih p (by omega) (by omega) (by omega),
          ih (p+1) (by omega) (by omega) (by omega)]
        congr 2; omega

/-- Ignore the replay's intermediate history slots. Only states from the
corresponding global diagonal onwards are candidates for decoding. -/
noncomputable def ca [Alphabet Γ] (hq : 16 ≤ Q) (C : Source α Γ Q) : Source (Letter C) Γ Q :=
  (hold (Normalize.raw Q (2*Q) (le_trans (by decide : 2 ≤ 16) hq) (Letter C)) ⨂ run hq C).map_project
    fun (gate,v) => gate.bind fun _ => v

theorem sample [Alphabet Γ] (data : Boundary C w a κ v) (hk : Q ≤ κ)
    (t p : ℕ) (hi : t+p < v.length) :
    (ca hq C).comp v t p =
      if start Q+(Q-1)*p ≤ t then
        C.comp w (κ+(Q-1)*a+t-start Q) (↑(a+p : ℕ))
      else none := by
  have ne := List.ne_nil_of_length_pos (by omega : 0 < v.length)
  simp only [ca,comp_of_map_project,ca_zip_comp,
    hold_at _ v p (2*Q+(Q-1)*p) _ (fun u => Normalize.raw_spec _ _ (by omega) v ne u p) t,start]
  split
  next h =>
    exact congrArg C.project (state C hq data hk t p (by unfold base; omega) (by omega) hi)
  · rfl

end CellularAutomata.PacketRestarts.Replay
