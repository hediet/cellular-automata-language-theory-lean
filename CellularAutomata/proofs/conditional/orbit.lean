import CellularAutomata.proofs.conditional.orbitHash

/-! Two contractions of a deterministic orbit. A timeout is a self-loop,
not a positive answer. The second cover is chosen on the *label* orbit
after the first cover has been fixed. -/

namespace CellularAutomata.Separation.Orbit
open Cslib Function Finset
noncomputable section

variable {X : Type} [DecidableEq X] {h v R : ℕ}

def Reaches (f : X → X) (x y : X) := ∃ n : ℕ, f^[n] x = y

omit [DecidableEq X] in
private theorem simple {f : X → X} {x y : X} {n : ℕ} (last : f^[n] x = y)
    (first : ∀ j, f^[j] x = y → n ≤ j) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (same : f^[i] x = f^[j] x) : i = j := by
  have shorten (a b : ℕ) (ha : a ≤ n) (eq : f^[a] x = f^[b] x) : a ≤ b := by
    have earlier : f^[n-a+b] x = y := by
      rw [iterate_add_apply, ← eq, ← iterate_add_apply, Nat.sub_add_cancel ha, last]
    have := first _ earlier
    omega
  exact le_antisymm (shorten i j hi same) (shorten j i hj same.symm)

theorem reaches_iff_power [Fintype X] {f : X → X} {x y : X} (stop : f y = y)
    {time : ℕ} (enough : Fintype.card X ≤ time) :
    Reaches f x y ↔ f^[time] x = y := by
  refine ⟨fun path => ?_, fun eq => ⟨time, eq⟩⟩
  unfold Reaches at path
  let n := Nat.find path
  have last : f^[n] x = y := Nat.find_spec path
  have short : n ≤ time := by
    have inj : Injective (fun i : Fin n => f^[i.val] x) := fun i j eq =>
      Fin.ext (simple last (fun _ => Nat.find_min' path) i.isLt.le j.isLt.le eq)
    simpa using (Fintype.card_le_of_injective _ inj).trans enough
  calc
    f^[time] x = f^[time-n] (f^[n] x) := by rw [← iterate_add_apply, Nat.sub_add_cancel short]
    _ = y := by rw [last, iterate_fixed stop]

/-- `none` is acceptance, `some none` the distinguished start. -/
abbrev Label (R v : ℕ) := Option (Option (Fin R × BitString v))

def decode (split : X ↪ BitString h × BitString v) (seeds : Fin R → Seed h v)
    (x y : X) : Label R v → X
  | none => y
  | some none => x
  | some (some (i, low)) =>
    let : Nonempty X := ⟨x⟩
    let pair := ((seeds i).2 + BitString.toeplitzMul (seeds i).1 low, low)
    let candidate := invFun split pair
    -- A guessed graph point can lie outside the padded state space.
    if split candidate = pair then candidate else x

def mark (split : X ↪ BitString h × BitString v) (seeds : Fin R → Seed h v)
    (y z : X) : Option (Label R v) :=
  if z = y then some none
  else if hit : ∃ i, residual split (seeds i).1 z = (seeds i).2 then
    some (some (some (Fin.find _ hit, (split z).2)))
  else none

variable (split : X ↪ BitString h × BitString v) (seeds : Fin R → Seed h v)
  (f : X → X) (x y : X)

private theorem decode_mark {z : X} {l : Label R v} (eq : mark split seeds y z = some l) :
    decode split seeds x y l = z := by
  unfold mark at eq
  split at eq
  · cases eq
    exact (by assumption : z = y).symm
  · split at eq
    · rename_i hit
      cases eq
      let : Nonempty X := ⟨x⟩
      have back := sub_eq_iff_eq_add.mp (Fin.find_spec hit)
      simp only [decode, ← back, Prod.mk.eta]
      rw [leftInverse_invFun split.injective z, ite_eq_left rfl]
    · contradiction

/-- Take at least one step, then stop at the first target or landmark. -/
def seek : ℕ → X → Option (Label R v)
  | 0, _ => none
  | n+1, z => (mark split seeds y (f z)).or (seek n (f z))

def tick : X ⊕ Label R v → X ⊕ Label R v
  | .inl z => match mark split seeds y (f z) with
    | none => .inl (f z)
    | some l => .inr l
  | .inr l => .inr l

theorem seek_power (n : ℕ) (z : X) :
    seek split seeds f y n z = ((tick split seeds f y)^[n] (.inl z)).getRight? := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [seek, iterate_succ_apply, tick]
    cases mark split seeds y (f z) with
    | none => exact ih _
    | some l =>
      show some l = ((tick split seeds f y)^[n] (.inr l)).getRight?
      rw [iterate_fixed (show tick split seeds f y (.inr l) = .inr l from rfl)]
      rfl

private theorem seek_sound {n : ℕ} {z : X} {l : Label R v}
    (found : seek split seeds f y n z = some l) :
    ∃ j, 0 < j ∧ j ≤ n ∧ f^[j] z = decode split seeds x y l := by
  induction n generalizing z with
  | zero => contradiction
  | succ n ih =>
    rw [seek] at found
    cases eq : mark split seeds y (f z) with
    | none =>
      rw [eq] at found
      obtain ⟨j, _, bound, step⟩ := ih (z := f z) found
      exact ⟨j+1, by omega, by omega, step⟩
    | some l' =>
      rw [eq] at found
      have : l' = l := Option.some.inj found
      subst l'
      exact ⟨1, by omega, by omega, (decode_mark split seeds x y eq).symm⟩

private theorem seek_prefix (z : X) {n j : ℕ} (pos : 0 < j) (fit : j ≤ n)
    (hit : mark split seeds y (f^[j] z) ≠ none) :
    ∃ l, seek split seeds f y n z = some l ∧ seek split seeds f y j z = some l := by
  induction n generalizing z j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [seek, seek]
      cases eq : mark split seeds y (f z) with
      | some l => exact ⟨l, rfl, rfl⟩
      | none =>
        have positive : 0 < j := Nat.pos_of_ne_zero fun e => by subst j; exact hit eq
        exact ih (f z) positive (by omega) hit

def jump (n : ℕ) (l : Label R v) : Label R v :=
  let z := decode split seeds x y l
  if z = y then none else (seek split seeds f y n z).getD l

private theorem sound (n : ℕ) (path : Reaches (jump split seeds f x y n) (some none) none) :
    Reaches f x y := by
  let g := jump split seeds f x y n
  let read := decode split seeds x y
  have step (l : Label R v) : Reaches f (read l) (read (g l)) := by
    unfold g jump
    dsimp only
    split
    · exact ⟨0, by assumption⟩
    · cases eq : seek split seeds f y n (decode split seeds x y l) with
      | none => exact ⟨0, rfl⟩
      | some r =>
        obtain ⟨j, _, _, move⟩ := seek_sound split seeds f x y eq
        exact ⟨j, move⟩
  have follow (i : ℕ) : Reaches f x (read (g^[i] (some none))) := by
    induction i with
    | zero => exact ⟨0, rfl⟩
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := step (g^[i] (some none))
      exact ⟨b+a, by rw [iterate_add_apply, ha, hb, iterate_succ_apply']⟩
  obtain ⟨i, hi⟩ := path
  change g^[i] (some none) = none at hi
  simpa only [hi, read, decode] using follow i

private def segment (n : ℕ) (z : X) := (range n).image fun i => f^[i+1] z

private theorem progress {n d : ℕ}
    (covered : ∀ z, n ≤ (segment f n z).card →
      ∃ w ∈ segment f n z, mark split seeds y w ≠ none)
    {z : X} (last : f^[d] z = y) (first : ∀ j, f^[j] z = y → d ≤ j) (pos : 0 < d) :
    ∃ l, seek split seeds f y n z = some l ∧
      ∃ j, 0 < j ∧ j ≤ d ∧ f^[j] z = decode split seeds x y l := by
  have event : ∃ j, 0 < j ∧ j ≤ n ∧ j ≤ d ∧ mark split seeds y (f^[j] z) ≠ none := by
    by_cases near : d ≤ n
    · exact ⟨d, pos, near, le_rfl, by simp [last, mark]⟩
    · have full : (segment f n z).card = n := by
        rw [segment, card_image_iff.mpr, card_range]
        intro i hi j hj eq
        simp only [mem_coe, mem_range] at hi hj
        exact Nat.succ.inj (simple last first (by omega) (by omega) eq)
      obtain ⟨w, hw, hit⟩ := covered z full.ge
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      rw [mem_range] at hi
      exact ⟨i+1, by omega, by omega, by omega, hit⟩
  obtain ⟨j, hj, fit, early, hit⟩ := event
  obtain ⟨l, found, short⟩ := seek_prefix split seeds f y z hj fit hit
  obtain ⟨k, hk, bound, move⟩ := seek_sound split seeds f x y short
  exact ⟨l, found, k, hk, bound.trans early, move⟩

private theorem complete {n : ℕ}
    (covered : ∀ z, n ≤ (segment f n z).card →
      ∃ w ∈ segment f n z, mark split seeds y w ≠ none)
    (path : Reaches f x y) : Reaches (jump split seeds f x y n) (some none) none := by
  let g := jump split seeds f x y n
  suffices ∀ d (l : Label R v), f^[d] (decode split seeds x y l) = y → Reaches g l none by
    obtain ⟨d, last⟩ := path
    exact this d (some none) last
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro l last
    let z := decode split seeds x y l
    by_cases done : z = y
    · exact ⟨1, by simp [g, jump, show decode split seeds x y l = y from done]⟩
    · by_cases shorter : ∃ j < d, f^[j] z = y
      · obtain ⟨j, small, eq⟩ := shorter
        exact ih j small l eq
      have first : ∀ j, f^[j] z = y → d ≤ j :=
        fun j eq => le_of_not_gt fun lt => shorter ⟨j, lt, eq⟩
      have pos : 0 < d := Nat.pos_of_ne_zero fun e => by subst d; exact done last
      obtain ⟨r, found, k, hk, bound, move⟩ :=
        progress split seeds f x y covered last first pos
      have next : g l = r := by
        change (if z = y then none else (seek split seeds f y n z).getD l) = r
        rw [ite_eq_right done, found]; rfl
      obtain ⟨i, hi⟩ := ih (d-k) (by omega) r (by
        rw [← move, ← iterate_add_apply, Nat.sub_add_cancel bound, last])
      exact ⟨i+1, by rw [iterate_succ_apply, next, hi]⟩

theorem contract [Fintype X] {q R n : ℕ} (positive : 0 < q) (few : Fintype.card X < q^R)
    (enough : q * 2^h ≤ n) :
    Reaches f x y ↔ ∃ seeds : Fin R → Seed h v,
      Reaches (jump split seeds f x y n) (some none) none := by
  constructor
  · intro path
    obtain ⟨family, hits⟩ := cover split (segment f n) positive few
    refine ⟨family, complete split family f x y ?_ path⟩
    intro z full
    obtain ⟨i, w, hw, eq⟩ := hits z (enough.trans full)
    refine ⟨w, hw, ?_⟩
    by_cases last : w = y <;> simp [mark, last,
      show ∃ j, residual split (family j).1 w = (family j).2 from ⟨i, eq⟩]
  · rintro ⟨family, path⟩
    exact sound split family f x y _ path

/-- A single fixed power tests the doubly contracted orbit. Timeouts and
bad seeds cannot create a path, even when the original orbit cycles. -/
theorem two_level [Fintype X] {q R h' v' jumps time : ℕ}
    (coarse : Label R v ↪ BitString h' × BitString v')
    (positive : 0 < q) (fineFit : Fintype.card X < q^R)
    (coarseFit : Fintype.card (Label R v) < q^R)
    (enough : q * 2^h' ≤ jumps)
    (clock : Fintype.card (Label R v') ≤ time) :
    Reaches f x y ↔ ∃ fine : Fin R → Seed h v, ∃ outer : Fin R → Seed h' v',
      let inner := jump split fine f x y (q * 2^h)
      let step := jump coarse outer inner (some none) none jumps
      step^[time] (some none) = none := by
  rw [contract split f x y positive fineFit le_rfl]
  apply exists_congr
  intro fine
  rw [contract coarse _ _ _ positive coarseFit enough]
  apply exists_congr
  intro outer
  refine reaches_iff_power ?_ clock
  simp [jump, decode]

end
end CellularAutomata.Separation.Orbit
