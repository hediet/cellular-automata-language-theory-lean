import CellularAutomata.proofs.uniform_local.moving.tape

/-!
# Backward routes with moving registers

The direction is the predecessor's displacement, not a signal velocity.
Along a route the arrival time decreases by zero, one or two. In the
zero case the rank strictly decreases, counting the origin last on
either diagonal. This is the bound needed for a finite scan.
-/

namespace CellularAutomata.UniformLocal.Motion

variable {α X Γ I : Type} (C : CArtTransducer α (Bool × X)) (w : Word α)

abbrev Guide (I X Γ : Type) := I → X → Option (Fin 3 × I) × Word Γ

variable (g : Guide I X Γ)

def route : ℕ → ℤ → I → Word Γ
  | 0,p,i => (g i (C.comp w 0 p).2).2
  | t+1,p,i =>
    let c := g i (C.comp w (t+1) p).2
    (c.1.elim [] fun a => route t (p+move a.1) a.2) ++ c.2

variable (k : ℕ)

def Seen (t : ℕ) (p : ℤ) :=
  marked C w t p = true ∧ ∀ s, faces s p → count C w s t p ≤ k

def Visible : ℕ → ℤ → I → Prop
  | 0,p,i => Seen C w k 0 p ∧ (g i (C.comp w 0 p).2).1 = none
  | t+1,p,i => Seen C w k (t+1) p ∧
    ∀ d j, (g i (C.comp w (t+1) p).2).1 = some (d,j) → Visible t (p+move d) j

theorem Visible.seen {C : CArtTransducer α (Bool × X)} {w : Word α} {g : Guide I X Γ}
    {k t p i} (h : Visible C w g k t p i) : Seen C w k t p := by
  cases t <;> exact h.1

def side (s home : Bool) (d : Fin 3) :=
  if home then decide (d ≠ 0) else s

def gap (s home : Bool) (d : Fin 3) : ℕ :=
  if d = 1 then 1 else if side s home d = decide (d = 2) then 0 else 2

theorem geometry (t : ℕ) (p : ℤ) (s : Bool) (facing : faces s p) (d : Fin 3) :
    let atHome := decide (p = 0)
    let next := side s atHome d
    let wait := gap s atHome d
    faces next (p+move d) ∧ wait ≤ 2 ∧
      arrival (t+1) p = arrival t (p+move d) + wait ∧
      (wait = 0 → p+move d ≠ 0 ∧ (p = 0 ∨ (next = s ∧ move d = out s))) := by
  cases s <;> fin_cases d <;> by_cases h : p = 0 <;>
    simp [faces,out,side,gap,move,arrival,h] at facing ⊢ <;> omega

def order (t : ℕ) (p : ℤ) (s : Bool) :=
  if p = 0 then k+1 else count C w s t p

theorem earlier {t p s i} (facing : faces s p) (h : Visible C w g k (t+1) p i)
    {d j} (step : (g i (C.comp w (t+1) p).2).1 = some (d,j))
    (now : gap s (decide (p = 0)) d = 0) :
    order C w k t (p+move d) (side s (decide (p = 0)) d) < order C w k (t+1) p s := by
  obtain ⟨face,_,_,dir⟩ := geometry t p s facing d
  obtain ⟨away,zero|⟨same,dir⟩⟩ := dir now
  · rw [order,ite_eq_right away,order,ite_eq_left zero]
    exact Nat.lt_succ_of_le ((h.2 d j step).seen.2 _ face)
  · rw [order,ite_eq_right away,same,dir,order]
    split
    · have bound := h.seen.2 s facing
      rw [count] at bound
      omega
    rw [count,h.seen.1,Bool.toNat_true]
    omega

abbrev Ticket (k : ℕ) (I : Type) := Bool × Seat k × I

def ticket (t : ℕ) (p : ℤ) (s : Bool) (i : I) : Ticket k I := (s,rank C w k t p s,i)

def fetch (e : Frame k X) (z : Ticket k I) : Option (ℕ × Ticket k I) × Word Γ :=
  let item := (e.2 z.1).2 z.2.1
  let here := home k e z.1 z.2.1
  let c := g z.2.2 item.1
  (c.1.map (fun a =>
    let next := side z.1 here a.1
    (gap z.1 here a.1,next,item.2 a.1 next,a.2)),c.2)

variable [Alphabet X]

theorem fetch_at {t p i} (s : Bool) (facing : faces s p) (h : Visible C w g k t p i) :
    let c := g i (C.comp w t p).2
    let here := decide (p = 0)
    fetch g k ((logCA C k).trace w (arrival t p)) (ticket C w k t p s i) =
      (c.1.map (fun a => (gap s here a.1,ticket C w k (t-1) (p+move a.1) (side s here a.1) a.2)),
        c.2) := by
  obtain ⟨item,location⟩ := delivered C w k t p s facing h.seen.1 (h.seen.2 _ facing)
  have atHome : home k ((logCA C k).trace w (arrival t p)) s (rank C w k t p s) =
      decide (p = 0) := by rw [Bool.eq_iff_iff,decide_eq_true_eq];exact location
  simp only [ticket,fetch,item,atHome]
  cases t with
  | zero => simp only [record,h.2,Option.map_none]
  | succ t => rfl

end CellularAutomata.UniformLocal.Motion
