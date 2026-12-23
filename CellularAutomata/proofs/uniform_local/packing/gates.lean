import CellularAutomata.proofs.uniform_local.packing.train

/-!
# Finite filters on a logical column

A bit gate selects every other event. A comparison gate consumes the
first event, passing the rest only if it matched. Empty ticks do not
affect either gate. Each column adds one tick of latency.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

inductive Gate (V : Type) where
  | pass
  | bit (odd : Bool)
  | check (expect : V)
  deriving DecidableEq, Fintype, Inhabited

namespace Gate

variable {E V : Type} (test : V → E → Bool)

abbrev Register (E : Type) := Option Bool × Option E

def step (g : Gate V) (s : Option Bool) (a : Option E) : Register E :=
  match a with
  | none => (s,none)
  | some x =>
    match g with
    | .pass => (s,some x)
    | .bit odd => (some (!s.getD false),if s.getD false = odd then some x else none)
    | .check v => (s.or (some (test v x)),if s = some true then some x else none)

def run (g : Gate V) (u : ℕ → Option E) : ℕ → Register E
  | 0 => (none,none)
  | t+1 => step test g (run g u t).1 (u t)

def send (g : Gate V) (u : ℕ → Option E) (t : ℕ) := (run test g u t).2

def accepts (g : Gate V) (u : ℕ → Option E) (t : ℕ) := (run test g u t).1 = some true

variable {u : ℕ → Option E} {b s l : ℕ} {f : ℕ → E}

private theorem parity (u : ℕ → Option E) (d : Bool) (t : ℕ) :
    (run test (.bit d) u t).1.getD false = decide ((Train.seen u t).length % 2 = 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,Train.next]
    cases u t with
    | none => simpa [step]
    | some x =>
      simp only [step,Option.getD_some,ih,Option.toList_some,List.length_append,
        List.length_singleton]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      omega

theorem head (u : ℕ → Option E) (v : V) (t : ℕ) :
    (run test (.check v) u t).1 = (Train.seen u t).head?.map (test v) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,Train.next,List.head?_append,ih]
    cases u t <;> cases (Train.seen u t).head? <;> rfl

private theorem out {g : Gate V} {t : ℕ} {x : E} (eq : send test g u t = some x) :
    ∃ q, t = q+1 ∧ u q = some x := by
  cases t with
  | zero => contradiction
  | succ q =>
    refine ⟨q,rfl,?_⟩
    rw [send,run] at eq
    cases a : u q with
    | none => rw [a] at eq; contradiction
    | some y =>
      rw [a] at eq
      cases g <;> simp only [step] at eq
      · exact eq
      all_goals split at eq <;> first | exact eq | contradiction

theorem delay (h : Train u b s l f) : Train (send test .pass u) (b+1) s l f := by
  intro t x
  cases t with
  | zero => simp [send,run]; intros; omega
  | succ t =>
    have eq : send test .pass u (t+1) = u t := by rw [send,run]; cases u t <;> rfl
    rw [eq,h]
    simp [Nat.add_right_comm b 1]

theorem select (pos : 0 < s) (h : Train u b s (2*l) f) (d : Bool) :
    Train (send test (.bit d) u) (b+1+s*d.toNat) (s*2) l (fun i => f (d.toNat+2*i)) := by
  have hit (j : ℕ) (lt : j < 2*l) :
      send test (.bit d) u (b+s*j+1) =
        if decide (j%2 = 1) = d then some (f j) else none := by
    rw [send,run,(h _ _).mpr ⟨j,lt,rfl,rfl⟩]
    simp only [step,parity,h.nth pos lt,List.length_map,List.length_range]
  intro t x
  constructor
  · intro got
    obtain ⟨q,rfl,e⟩ := out test got
    obtain ⟨j,lt,rfl,rfl⟩ := (h _ _).mp e
    rw [hit j lt] at got
    split at got
    next bit =>
      have eq : j = d.toNat+2*(j/2) := by
        cases d <;> simp at bit ⊢ <;> omega
      refine ⟨j/2,by omega,?_,congrArg f eq.symm⟩
      calc
        _ = b+s*(d.toNat+2*(j/2))+1 := congrArg (fun i => b+s*i+1) eq
        _ = _ := by ring
    contradiction
  rintro ⟨i,lt,rfl,rfl⟩
  rw [show b+1+s*d.toNat+s*2*i = b+s*(d.toNat+2*i)+1 by ring,
    hit _ (by cases d <;> simp <;> omega),ite_eq_left (by cases d <;> simp)]

theorem consume (pos : 0 < s) (h : Train u b s (l+1) f) (v : V) :
    Train (send test (.check v) u) (b+s+1) s (if test v (f 0) then l else 0)
      (fun i => f (i+1)) := by
  have first : send test (.check v) u (b+s*0+1) = none := by
    rw [send,run,head,h.nth pos (by omega),(h _ _).mpr ⟨0,by omega,rfl,rfl⟩]
    rfl
  have later (i : ℕ) (lt : i < l) :
      send test (.check v) u (b+s*(i+1)+1) =
        if test v (f 0) then some (f (i+1)) else none := by
    rw [send,run,head,h.nth pos (by omega),(h _ _).mpr ⟨i+1,by omega,rfl,rfl⟩,
      List.range_succ_eq_map]
    simp [step]
  intro t x
  constructor
  · intro got
    obtain ⟨q,rfl,e⟩ := out test got
    obtain ⟨_|i,lt,rfl,rfl⟩ := (h _ _).mp e
    · simp only [Nat.mul_zero,Nat.add_zero] at first
      rw [first] at got; contradiction
    rw [later i (by omega)] at got
    split at got
    next ok => exact ⟨i,by rw [ite_eq_left ok]; omega,by ring,rfl⟩
    contradiction
  rintro ⟨i,lt,rfl,rfl⟩
  split at lt
  next ok => rw [show b+s+1+s*i = b+s*(i+1)+1 by ring,later i lt,ite_eq_left ok]
  omega

theorem stopped (h : Train u b s 0 f) (g : Gate V) (b' : ℕ) (f' : ℕ → E) :
    Train (send test g u) b' s 0 f' := by
  intro t x
  have no : send test g u t ≠ some x := by
    intro hit
    obtain ⟨q,_,e⟩ := out test hit
    simp [h q x] at e
  simp [no]

end Gate
end CellularAutomata.UniformLocal.Pace.Packing
