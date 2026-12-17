import CellularAutomata.proofs.advice_theory.packet_restarts.regroup

/-!
# Adaptive packet boundaries

The fast signal advances one cell per tick, the slow one takes two ticks.
When the fast signal beats the packet diagonal the cell becomes a boundary.
It waits for the diagonal, the slow signal and the readiness of all packets
through this one, then sends both signals on together. Other cells just
relay them. The slow signal prevents the next gap shrinking too abruptly.
-/

namespace CellularAutomata.PacketRestarts

open scoped Fin.CommRing

structure Schedule where
  Q : ℕ
  κ : ℕ
  width : 16 ≤ Q
  startup : Q ≤ κ
  time : ℕ → ℕ

structure Pulse where
  fast : ℕ
  slow : ℕ
  color : Fin 3

namespace Schedule

variable (S : Schedule)

def clock (p : ℕ) := S.κ+(S.Q-1)*p

theorem cone (p : ℕ) : S.clock p + p = S.κ+S.Q*p := by
  have := S.width
  rw [clock,Nat.add_assoc,← Nat.succ_mul,show (S.Q-1).succ = S.Q by omega]

def ready : ℕ → ℕ
  | 0 => max (S.time 0) 1
  | p+1 => max (S.time (p+1)) (ready p+1)

def send (p : ℕ) (v : Pulse) : Pulse :=
  if v.fast ≤ S.clock p then
    let t := max (S.clock p) (max v.slow (S.ready p))
    ⟨t,t,v.color+1⟩
  else v

def pulse : ℕ → Pulse
  | 0 => ⟨1,1,0⟩
  | p+1 =>
    let v := S.send p (pulse p)
    ⟨v.fast+1,v.slow+2,v.color⟩

def Active (p : ℕ) := (S.pulse p).fast ≤ S.clock p

def Flag (c : Fin 3) (p : ℕ) := p = 0 ∨ S.Active p ∧ (S.pulse p).color = c

theorem initial : S.Active 0 := by
  have := S.width
  have := S.startup
  simp [Active,pulse,clock]; omega

theorem ordered (p : ℕ) : (S.pulse p).fast ≤ (S.pulse p).slow := by
  induction p with
  | zero => exact le_rfl
  | succ p ih =>
    simp only [pulse,send]
    split <;> simp
    omega

theorem available {p b : ℕ} (le : p ≤ b) : S.time p ≤ S.ready b := by
  induction le with
  | refl => cases p <;> simp [ready]
  | step _ ih => rw [ready]; omega

def launch (a : ℕ) := max (S.clock a) (max (S.pulse a).slow (S.ready a))

structure Gap (a b : ℕ) : Prop where
  lt : a < b
  first : S.Active a
  last : S.Active b
  clear : ∀ i, a < i → i < b → ¬ S.Active i

variable {S} {a b c d : ℕ}

private theorem relay (start : S.Active a) (lt : a < b)
    (clear : ∀ i, a < i → i < b → ¬ S.Active i) :
    S.pulse b = ⟨S.launch a+(b-a), S.launch a+2*(b-a), (S.pulse a).color+1⟩ := by
  induction b,lt using Nat.le_induction with
  | base =>
    unfold Active at start
    rw [pulse,send,ite_eq_left start]
    simp [launch]
  | succ b h ih =>
    have no := clear b h (by omega)
    unfold Active at no
    rw [pulse,send,ite_eq_right no,ih (fun i lo hi => clear i lo (by omega))]
    simp only [show b+1-a = b-a+1 by omega,Nat.mul_add_one,Nat.add_assoc]

theorem next (start : S.Active a) : ∃ b, S.Gap a b := by
  classical
  have existsLater : ∃ i, a < i ∧ S.Active i := by
    by_contra! no
    let b := a+S.launch a+1
    have lt : a < b := by dsimp [b]; omega
    apply no b lt
    rw [Active,relay start lt (fun i hi _ => no i hi)]
    have hb := Nat.mul_le_mul_right b S.width
    have := S.cone b
    dsimp [b] at *
    omega
  exact ⟨Nat.find existsLater,(Nat.find_spec existsLater).1,start,(Nat.find_spec existsLater).2,
    fun i lo hi active => Nat.find_min existsLater hi ⟨lo,active⟩⟩

theorem previous (last : S.Active b) (pos : 0 < b) : ∃ a, S.Gap a b := by
  classical
  let a := Nat.findGreatest S.Active (b-1)
  have le : a ≤ b-1 := Nat.findGreatest_le _
  refine ⟨a,by omega,Nat.findGreatest_spec (by omega) S.initial,last,?_⟩
  intro i hi lt h
  have : i ≤ a := Nat.le_findGreatest (by omega) h
  omega

theorem across (S : Schedule) (p : ℕ) : ∃ a b, S.Gap a b ∧ a ≤ p ∧ p < b := by
  classical
  let a := Nat.findGreatest S.Active p
  have le : a ≤ p := Nat.findGreatest_le _
  have first : S.Active a := Nat.findGreatest_spec (Nat.zero_le p) S.initial
  obtain ⟨b,g⟩ := next first
  exact ⟨a,b,g,le,lt_of_not_ge fun h => g.lt.not_ge (Nat.le_findGreatest h g.last)⟩

namespace Gap

theorem arrival (g : S.Gap a b) :
    S.pulse b = ⟨S.launch a+(b-a), S.launch a+2*(b-a), (S.pulse a).color+1⟩ :=
  relay g.first g.lt g.clear

theorem on_time (g : S.Gap a b) : S.launch a+(b-a) ≤ S.clock b := by
  have := g.last
  rwa [Active,g.arrival] at this

theorem finished (g : S.Gap a b) {p : ℕ} (h : p ≤ a) :
    S.time p+p ≤ S.κ+S.Q*b := by
  have le : S.ready a ≤ S.launch a := by unfold launch; omega
  have := S.available h
  have := g.on_time
  have := S.cone b
  have := g.lt
  omega

theorem close (g : S.Gap a b) : S.clock b ≤ S.launch a+(b-a)+S.Q := by
  have lo := g.lt
  have last := S.cone b
  rcases eq_or_lt_of_le (show a ≤ b-1 by omega) with eq|lt
  · have ha := S.cone a
    rw [show S.Q*b = S.Q*a+S.Q by rw [show b = a+1 by omega,Nat.mul_add_one]] at last
    have : S.clock a ≤ S.launch a := le_max_left ..
    omega
  · have late := g.clear (b-1) lt (by omega)
    rw [Active,relay g.first lt (fun i hi hi' => g.clear i hi (by omega))] at late
    have prev := S.cone (b-1)
    rw [Nat.mul_sub,Nat.mul_one] at prev
    dsimp only at late
    omega

theorem slow (g : S.Gap a b) : (S.pulse b).slow ≤ S.clock b+(b-a) := by
  rw [g.arrival]
  have := g.on_time
  dsimp; omega

theorem shrink (g : S.Gap a b) (h : S.Gap b c) : b-a ≤ S.Q*(c-b)+S.Q := by
  have prev := g.close
  have next := h.on_time
  have slow : (S.pulse b).slow ≤ S.launch b :=
    (le_max_left _ _).trans (le_max_right ..)
  rw [g.arrival] at slow
  have hb := S.cone b
  have hc := S.cone c
  have := h.lt
  dsimp only at slow
  rw [Nat.mul_sub]
  omega

theorem spaced (g : S.Gap a b) (h : S.Gap b c) (k : S.Gap c d) :
    ∀ p, a < p → p < d → ¬ S.Flag (S.pulse a).color p := by
  intro p lo hi flag
  obtain ⟨act,col⟩ := flag.resolve_left (by omega)
  have hb := h.lt
  have hc := k.lt
  have cases : p = b ∨ p = c := by
    rcases lt_trichotomy p b with f|f|f
    · exact (g.clear _ lo f act).elim
    · exact .inl f
    rcases lt_trichotomy p c with e|e|e
    · exact (h.clear _ f e act).elim
    · exact .inr e
    exact (k.clear _ e hi act).elim
  rcases cases with rfl|rfl
  · rw [g.arrival] at col
    exact (by decide : ∀ i : Fin 3, i+1 ≠ i) _ col
  · rw [h.arrival,g.arrival] at col
    exact (by decide : ∀ i : Fin 3, i+1+1 ≠ i) _ col

end Gap

end Schedule
end CellularAutomata.PacketRestarts
