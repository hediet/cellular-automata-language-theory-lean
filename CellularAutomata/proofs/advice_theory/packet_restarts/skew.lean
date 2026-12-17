import CellularAutomata.proofs.advice_theory.local_horizon.normalize

/-!
# Narrowing a packet source along its right cones

Cell `p` stores eight original cells `8*p+j`. Instead of advancing eight
ticks per step, keep `position + time` fixed, up to a startup delay of eight.
The right neighbour of an interior lane is computed in the *same* step,
so the finite combinational rule evaluates the lanes from right to left.
The left neighbour comes from two steps ago. At the two seams both inputs
come from adjacent packets one step ago.
-/

namespace CellularAutomata.PacketRestarts

open CellAutomaton LocalHorizon

variable {α β : Type} [Alphabet α]

section

attribute [local semireducible] TraceKx.C

def history (k : ℕ) [NeZero k] (C : CArtTransducer α β) :
    CArtTransducer α (Fin (k+1) → C.Q) :=
  let H : TraceKx := ⟨k,Option α,C.Q,{ C with project := id }⟩
  { H.C with project := fun s => s }

theorem history_at (k : ℕ) [NeZero k] (C : CArtTransducer α β) (w : Word α)
    (t : ℕ) (p : ℤ) (j : Fin (k+1)) :
    (history k C).comp w t p j = C.nextt w (t+j.val-k) p := by
  let H : TraceKx := ⟨k,Option α,C.Q,{ C with project := id }⟩
  exact H.state_eq (word_to_config w) t p j

end

namespace Skew

variable (C : CArtTransducer α β)

private abbrev Lanes := Fin 8 → C.Q

private def fill (start : Fin 8 → Option (Option α)) (l r : C.Q)
    (current past : Lanes C) (j : Fin 8) : C.Q :=
  match start j with
  | some x => C.embed x
  | none => C.δ (if h : 0 < j.val then past ⟨j.val-1,by omega⟩ else l)
      (current j)
      (if h : j.val+1 < 8 then fill start l r current past ⟨j.val+1,h⟩ else r)
termination_by 8-j.val
decreasing_by simp; omega

private def seeds (α : Type) [Alphabet α] :
    CArtTransducer α (Fin 8 → Option (Option α)) :=
  let R := Normalize.raw 8 8 (by decide) α
  (history 7 R).map_project fun rows j =>
    (R.project (rows ⟨7-j.val,by omega⟩)).map (· j)

private theorem seeds_at (w : Word α) (ne : w ≠ []) (p u : ℕ) (j : Fin 8) :
    (seeds α).comp w (8+7*p+j.val+u) p j =
      if u = 0 then some (word_to_config w (↑(8*p+j.val : ℕ))) else none := by
  let R := Normalize.raw 8 8 (by decide) α
  rw [seeds,comp_of_map_project]
  change (R.project ((history 7 R).comp w _ _ ⟨7-j.val,by omega⟩)).map _ = _
  rw [history_at,← comp_apply,show 8+7*p+j.val+u+(7-j.val)-7 = 8+7*p+u by omega]
  rw [Normalize.raw_spec _ _ (by decide) w ne]
  simp [SpeedupKx.compress, show (p:ℤ)*8+j.val = ↑(8*p+j.val : ℕ) by omega]

private def control (C : CArtTransducer α β) :=
  (seeds α ⨂ history 8 C) ⨂ idCA (Option α)

private abbrev S := (control C).Q × Lanes C × Lanes C

private def step (l c r : S C) : S C :=
  let next := (control C).δ l.1 c.1 r.1
  let left := (control C).project l.1
  let edge := left.2.isNone && ((control C).project c.1).2.isSome
  (next,fill C ((control C).project next).1.1 (if edge then left.1.2 0 else l.2.1 7)
    (r.2.1 0) c.2.1 c.2.2,c.2.1)

def ca : CArtTransducer α (Fin 8 → β) where
  Q := S C
  embed x := ((control C).embed x,default,default)
  δ := step C
  project s j := C.project (s.2.1 j)

private theorem controls (w : Word α) (t : ℕ) (p : ℤ) :
    ((ca C).nextt w t p).1 = (control C).nextt w t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    change (control C).δ _ _ _ = _
    rw [ih,ih,ih]

private theorem previous (w : Word α) (t p : ℕ) (ht : 0 < t) :
    ((ca C).nextt w t p).2.2 = ((ca C).nextt w (t-1) p).2.1 := by
  cases t with
  | zero => omega
  | succ t => rw [nextt_succ,next_apply]; rfl

omit [Alphabet α] in
private theorem edge (w : Word α) (ne : w ≠ []) (p : ℕ) :
    ((word_to_config w ((p:ℤ)-1)).isNone && (word_to_config w p).isSome) =
      decide (p = 0) := by
  have := List.length_pos_of_ne_nil ne
  unfold word_to_config
  split <;> split <;> simp <;> omega

private theorem row (w : Word α) (ne : w ≠ []) (t p : ℕ) :
    ((ca C).nextt w (t+1) p).2.1 =
      fill C ((seeds α).comp w (t+1) p)
        (if p = 0 then C.nextt w (t-8) ((p:ℤ)-1) else ((ca C).nextt w t ((p:ℤ)-1)).2.1 7)
        (((ca C).nextt w t ((p:ℤ)+1)).2.1 0)
        ((ca C).nextt w t p).2.1 ((ca C).nextt w t p).2.2 := by
  rw [nextt_succ,next_apply]
  change (step C _ _ _).2.1 = _
  simp only [step,controls,← next_apply,← nextt_succ,← comp_apply]
  simp only [control,ca_zip_comp,idCA.comp_spec,history_at,Fin.val_zero,Nat.add_zero]
  rw [show (idCA (Option α)).embed_config (word_to_config w) = word_to_config w from rfl,
    edge w ne p]
  simp only [decide_eq_true_eq]

private theorem lane (w : Word α) (ne : w ≠ []) (u : ℕ) (p : ℕ) (j : Fin 8) :
    ((ca C).nextt w (8+7*p+j.val+u) p).2.1 j = C.nextt w u (↑(8*p+j.val : ℕ)) := by
  induction u generalizing p j with
  | zero =>
    rw [show 8+7*p+j.val+0 = 7+7*p+j.val+1 by omega,row C w ne,fill]
    rw [show 7+7*p+j.val+1 = 8+7*p+j.val+0 by omega,seeds_at w ne]
    rfl
  | succ u ih =>
    let t := 8+7*p+j.val+u
    have eq : 8+7*p+j.val+(u+1) = t+1 := rfl
    rw [eq,row C w ne,fill]
    rw [eq.symm,seeds_at w ne]
    simp only [Nat.succ_ne_zero,ite_false]
    rw [nextt_succ C,next_apply,ih p j]
    congr 1
    · split
      next h =>
        rw [previous _ _ _ _ (by omega)]
        rw [show 8+7*p+j.val+u-1 = 8+7*p+(j.val-1)+u by omega,
          show (↑(8*p+j.val : ℕ):ℤ)-1 = ↑(8*p+(j.val-1) : ℕ) by omega]
        exact ih p ⟨j.val-1,by omega⟩
      next h =>
        have zero : j.val = 0 := by omega
        split
        next hp => simp [t,hp,zero]
        next hp =>
          rw [show (p:ℤ)-1 = ↑(p-1 : ℕ) by omega]
          rw [show t = 8+7*(p-1)+7+u by dsimp [t];omega,
            show (↑(8*p+j.val : ℕ):ℤ)-1 = ↑(8*(p-1)+7 : ℕ) by omega]
          exact ih (p-1) 7
    · split
      next h =>
        have right := ih p ⟨j.val+1,h⟩
        rw [show 8+7*p+(⟨j.val+1,h⟩ : Fin 8).val+u = t+1 by dsimp [t];omega,
          row C w ne,show (↑(8*p+(⟨j.val+1,h⟩ : Fin 8).val : ℕ) : ℤ) =
            ↑(8*p+j.val : ℕ)+1 by dsimp;omega] at right
        exact right
      next h =>
        rw [show (p:ℤ)+1 = ↑(p+1 : ℕ) by omega]
        rw [show t = 8+7*(p+1)+0+u by dsimp [t];omega,
          show (↑(8*p+j.val : ℕ):ℤ)+1 = ↑(8*(p+1)+0 : ℕ) by omega]
        exact ih (p+1) 0

theorem sample (w : Word α) (ne : w ≠ []) (p t : ℕ) (j : Fin 8)
    (ht : 8+7*p+j.val ≤ t) :
    (ca C).comp w t p j = C.comp w (t-(8+7*p+j.val)) (↑(8*p+j.val : ℕ)) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left]
  exact congrArg C.project (lane C w ne u p j)

end Skew
end CellularAutomata.PacketRestarts
