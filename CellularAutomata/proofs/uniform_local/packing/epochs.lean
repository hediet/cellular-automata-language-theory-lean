import CellularAutomata.proofs.uniform_local.packing.events

/-!
# A one-event summary between two physical rows

Each copy of the simulation can carry just one bit of the source
label. An arbitrary number of copies of a *term* consumes no logical
height and contributes no events. At the later boundary we only need
the last event, not a history of the intervening rows.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open Motion (move)

variable {α β E I J : Type} (C : CellAutomaton (Option β) (Option E))
    (T : Table (Option α) (Option β)) (x : Word α)
    (start : ℕ) (label : ℤ → T.Slot → Option I)

def summary : ℕ → ℤ → T.Slot → Option (I × Option E)
  | 0,p,i => (label p i).map fun a => (a,none)
  | k+1,p,i =>
    let cmd := inspect C T x (start+k) p i
    cmd.1.bind fun j => (summary k (p+move j.1) j.2).map fun a =>
      (a.1,cmd.2.getLast?.or a.2)

theorem summary_map (g : I → J) (k p i) :
    summary C T x start (fun q j => (label q j).map g) k p i =
      (summary C T x start label k p i).map (fun a => (g a.1,a.2)) := by
  induction k generalizing p i with
  | zero => simp [summary,Function.comp_def]
  | succ k ih =>
    rw [summary,summary]
    cases h : (inspect C T x (start+k) p i).1 with
    | none => simp [h]
    | some j => simp [ih,Function.comp_def]

variable {T x start} {k h D : ℕ} {p : ℤ} {i : T.Slot}

theorem source (eq : summary C T x start label k p i = some (a,b)) :
    ∃ q j, start + Int.natAbs q ≤ start+k+p.natAbs ∧ label q j = some a := by
  induction k generalizing p i b with
  | zero =>
    rw [summary] at eq
    obtain ⟨tag,mem,same⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨p,i,le_rfl,by rwa [← (Prod.mk.inj same).1]⟩
  | succ k ih =>
    rw [summary] at eq
    obtain ⟨j,_,rest⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨⟨c,d⟩,prev,same⟩ := Option.map_eq_some_iff.mp rest
    obtain rfl : c = a := (Prod.mk.inj same).1
    obtain ⟨q,l,early,tag⟩ := ih prev
    have := UnitRate.bounds j.1
    exact ⟨q,l,by omega,tag⟩

theorem summary_before {w : Word α} (pre : w <+: x)
    (inside : start+k+p.natAbs < w.length) (i : T.Slot) :
    summary C T x start label k p i = summary C T w start label k p i := by
  induction k generalizing p i with
  | zero => rfl
  | succ k ih =>
    rw [summary,summary,inspect_before C pre (by omega)]
    apply congrArg (Option.bind _)
    funext j
    have := UnitRate.bounds j.1
    rw [ih (by omega)]

theorem summary_hit {y : Word β} (cost : Bounds T D)
    (hit : Holds T x (start+k) p i h y) (tall : D+D*k < h) :
    ∃ q j a, start + Int.natAbs q ≤ start+k+p.natAbs ∧
      a ≤ h ∧ h ≤ a+D*k ∧ Holds T x start q j a y ∧
      summary C T x start label k p i =
        (label q j).map fun v => (v,(between C y a h).getLast?) := by
  induction k generalizing p i h with
  | zero =>
    exact ⟨p,i,h,le_rfl,le_rfl,by simp,hit,by rw [between_empty C y le_rfl]; rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ] at tall ⊢
    obtain ⟨l,r,rh,hr,cmd,prev⟩ := inspect_step C (t := start+k) cost hit (by omega)
    obtain ⟨q,j,a,inside,ar,ra,found,eq⟩ := ih prev (by omega)
    have := UnitRate.bounds l.1
    refine ⟨q,j,a,by omega,ar.trans rh,by omega,found,?_⟩
    rw [summary,cmd,← join C y ar rh,List.getLast?_append]
    simp only [Option.bind_some,eq,Option.map_map,Function.comp_def]

abbrev Address (σ : Type) (G : ℕ) := Fin G × Bool × σ

def stamp {σ : Type} (n G t : ℕ) (p : ℤ) (i : σ) : Option (Address σ G) :=
  if h : n ≤ t+p.natAbs+G ∧ t+p.natAbs < n then
    some (⟨n-(t+p.natAbs+1),by omega⟩,decide (0 ≤ p),i)
  else none

def position {σ : Type} {G : ℕ} (n t : ℕ) (z : Address σ G) : ℤ :=
  let d := n-(t+z.1.val+1)
  if z.2.1 then d else -↑d

theorem stamp_eq {σ : Type} {n G t : ℕ} {i : σ} {z : Address σ G}
    (eq : stamp n G t p i = some z) : position n t z = p ∧ z.2.2 = i := by
  unfold stamp at eq
  split at eq
  · obtain rfl := Option.some.inj eq
    refine ⟨?_,rfl⟩
    simp only [position,decide_eq_true_eq]
    split <;> omega
  contradiction

theorem stamped {σ : Type} {n G t : ℕ} (i : σ)
    (lo : n ≤ t+p.natAbs+G) (hi : t+p.natAbs < n) :
    ∃ z, stamp n G t p i = some z := by
  rw [stamp,dite_eq_left ⟨lo,hi⟩]
  exact ⟨_,rfl⟩

end CellularAutomata.UniformLocal.Pace.Packing
