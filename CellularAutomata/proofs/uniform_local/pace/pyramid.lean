import CellularAutomata.proofs.uniform_local.prefixes

/-!
# Space needed to build a target cone along a single diagonal

Use only the left and middle children. At depth `d`, taking the left
child `j` times removes `d+j` letters, so the top of a sufficiently
long cone contains a triangular grid of distinct terms.

A pebble carries a term and a budget of levels built without outside
help. Track a path through the grid avoiding the old pebbles. To close
all paths in one step, each of the `k+1` exits must be covered by a new
pebble or cut off by an old one. The detours from the open path to
different exits are disjoint once they leave it. This argument allows
copying, recomputation, and arbitrarily many steps on the diagonal.
-/

namespace CellularAutomata.UniformLocal.Pyramid

variable {β : Type}

abbrev Pebble (β : Type) := Term (Option β) × ℕ

def Supported (s : Finset (Pebble β)) (b : ℕ) (u : Term (Option β)) :=
  ∃ z ∈ s, z.1 = u ∧ b < z.2

def Move (old new : Finset (Pebble β)) :=
  ∀ b l c r, Supported new (b+1) (.node l c r) →
    Supported old (b+1) (.node l c r) ∨ Supported new b l ∧ Supported new b c

variable {k h : ℕ} {v : Word β} {p : ℕ → ℕ}

private def Path (k : ℕ) (p : ℕ → ℕ) : Prop :=
  p 0 = 0 ∧ ∀ d < k, p d ≤ p (d+1) ∧ p (d+1) ≤ p d + 1

private theorem Path.bound (route : Path k p) {d : ℕ} (le : d ≤ k) : p d ≤ d := by
  induction d with
  | zero => exact route.1.le
  | succ d ih =>
    have := route.2 d le
    have := ih (by omega)
    omega

private def detour (k : ℕ) (p : ℕ → ℕ) (j d : ℕ) :=
  max (j+d-k) (min j (p d))

private theorem Path.detour_path (route : Path k p) {j : ℕ} (le : j ≤ k) :
    Path k (detour k p j) := by
  refine ⟨by unfold detour;rw [route.1];omega,fun d lt => ?_⟩
  have := route.2 d lt
  unfold detour
  omega

private def point (h : ℕ) (v : Word β) (d j : ℕ) :=
  tip (h-d) (v.take (v.length-d-j))

private theorem unique (tall : k ≤ h) (fits : v.length ≤ h+1) (long : 2*k < v.length)
    {d e i j : ℕ} (a : d ≤ k) (b : e ≤ k) (left : i ≤ d) (right : j ≤ e)
    (same : point h v d i = point h v e j) : d = e ∧ i = j := by
  have height := congrArg Term.height same
  simp only [point,tip_height] at height
  have size := congrArg (fun t => t.payload.length) same
  simp only [point,tip_payload _ _ (show (v.take (v.length-d-i)).length ≤ 2*(h-d)+1 by
    rw [List.length_take];omega),tip_payload _ _ (show
    (v.take (v.length-e-j)).length ≤ 2*(h-e)+1 by rw [List.length_take];omega),
    List.length_take] at size
  omega

private theorem children {d i : ℕ} (lt : d < h) :
    point h v d i =
      .node (point h v (d+1) (i+1)) (point h v (d+1) i)
        (tip (h-(d+1)) (v.take (v.length-d-i))) := by
  unfold point
  rw [show h-d = h-(d+1)+1 by omega,tip]
  simp only [List.dropLast_eq_take,List.length_take,List.take_take]
  congr 3 <;> omega

variable {old new : Finset (Pebble β)}

private def Hit (h : ℕ) (v : Word β) (k : ℕ) (s : Finset (Pebble β)) (p : ℕ → ℕ) (d : ℕ) :=
  Supported s (k-d) (point h v d (p d))

private theorem follow (tall : k ≤ h) (step : Move old new) (route : Path k p)
    (d : ℕ) (le : d ≤ k) (hit : Hit h v k new p d) :
    ∃ e ≤ k, Hit h v k old p e ∨ (e = k ∧ Hit h v k new p e) := by
  by_cases last : d = k
  · exact ⟨d,le,.inr ⟨last,hit⟩⟩
  have more : ¬Hit h v k old p d → Hit h v k new p (d+1) := by
    intro free
    rw [Hit,show k-d = k-(d+1)+1 by omega,children (by omega : d < h)] at hit free
    obtain ⟨l,c⟩ := (step _ _ _ _ hit).resolve_left free
    have := route.2 d (by omega)
    unfold Hit
    rcases (show p (d+1) = p d ∨ p (d+1) = p d+1 by omega) with eq|eq
    · rw [eq];exact c
    · rw [eq];exact l
  by_cases blocked : Hit h v k old p d
  · exact ⟨d,le,.inl blocked⟩
  exact follow tall step route (d+1) (by omega) (more blocked)
termination_by k-d

def Open (h : ℕ) (v : Word β) (k : ℕ) (s : Finset (Pebble β)) :=
  ∃ p, Path k p ∧ ∀ d ≤ k, ¬Hit h v k s p d

theorem empty (h : ℕ) (v : Word β) (k : ℕ) : Open h v k ∅ :=
  ⟨fun _ => 0,⟨rfl,fun _ _ => ⟨le_rfl,Nat.zero_le _⟩⟩,by simp [Hit,Supported]⟩

theorem Open.free (ok : Open h v k new) : ¬Supported new k (tip h v) := by
  obtain ⟨p,route,avoid⟩ := ok
  simpa [Hit,point,route.1] using avoid 0 (Nat.zero_le _)

theorem Open.advance [DecidableEq β] (tall : k ≤ h) (fits : v.length ≤ h+1)
    (long : 2*k < v.length) (space : old.card + new.card ≤ k)
    (step : Move old new) (before : Open h v k old) : Open h v k new := by
  obtain ⟨p,route,avoid⟩ := before
  by_contra closed
  have paths (j : Fin (k+1)) := route.detour_path (Nat.le_of_lt_succ j.isLt)
  have block (j : Fin (k+1)) :
      ∃ (d : ℕ) (z : ↥(old ∪ new)), d ≤ k ∧ z.val.1 = point h v d (detour k p j d) ∧
        (d = k ∨ detour k p j d ≠ p d) := by
    have blocked : ¬∀ d ≤ k, ¬Hit h v k new (detour k p j) d :=
      fun no => closed ⟨_,paths j,no⟩
    push Not at blocked
    obtain ⟨d,le,hit⟩ := blocked
    obtain ⟨e,he,off|last⟩ := follow tall step (paths j) d le hit
    · obtain ⟨z,hz,same,cost⟩ := off
      refine ⟨e,⟨z,Finset.mem_union_left _ hz⟩,he,same,.inr fun eq => ?_⟩
      rw [eq] at same
      exact avoid e he ⟨z,hz,same,cost⟩
    · obtain ⟨z,hz,same,_⟩ := last.2
      exact ⟨e,⟨z,Finset.mem_union_right _ hz⟩,he,same,.inl last.1⟩
  choose d z le same off using block
  have inj : Function.Injective z := by
    intro i j eq
    have terms := (same i).symm.trans ((congrArg (fun x => x.val.1) eq).trans (same j))
    obtain ⟨depth,pos⟩ := unique tall fits long (le i) (le j)
      ((paths i).bound (le i)) ((paths j).bound (le j)) terms
    have away := off i
    rw [depth] at away pos
    apply Fin.ext
    unfold detour at away pos
    omega
  have size := Fintype.card_le_of_injective z inj
  rw [Fintype.card_fin,Fintype.card_coe] at size
  exact (Nat.not_lt_of_ge ((Finset.card_union_le old new).trans space)) size

end CellularAutomata.UniformLocal.Pyramid
