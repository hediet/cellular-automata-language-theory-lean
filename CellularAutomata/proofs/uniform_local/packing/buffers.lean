import CellularAutomata.proofs.uniform_local.packing.epochs

/-!
# Recovering a sparse observer stream across epoch boundaries

At each boundary transfer a bounded suffix from the decoded source,
appending at most one event. The initial buffer need not be clean when
the exact part of the stream begins. Even a partial first epoch works.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

variable {α β E : Type} {n G B b k a h D lo : ℕ} {p : ℤ}

def recent (b : ℕ) (u : Word E) := u.drop (u.length-b)

theorem recent_suffix {u v : Word E} (sub : u <:+ v) (fits : u.length ≤ b) :
    u <:+ recent b v := by
  refine List.suffix_of_suffix_length_le sub (List.drop_suffix ..) ?_
  rw [recent,List.length_drop]
  have := sub.length_le
  omega

private theorem singleton {v : Word E} (len : v.length ≤ 1) :
    v.getLast?.toList = v := by
  cases v with
  | nil => rfl
  | cons a t =>
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at len; omega)
    rfl

variable (C : CellAutomaton (Option β) (Option E)) (T : Table (Option α) (Option β))
    (x : Word α) (n G B b : ℕ)

def buffer : ℕ → ℤ → T.Slot → Word E
  | 0,_,_ => []
  | k+1,p,i =>
    let s := k*B
    match summary C T x s (stamp n G s) B p i with
    | none => []
    | some (z,e) => recent b (buffer k (position n s z) z.2.2 ++ e.toList)

theorem capacity (k p i) : (buffer C T x n G B b k p i).length ≤ b := by
  cases k with
  | zero => simp [buffer]
  | succ k =>
    rw [buffer]
    dsimp only
    split <;> simp only [recent,List.length_drop,List.length_nil] <;> omega

variable {T x n G B b} {i : T.Slot}

/-- The same terminal buffer can be computed by a shorter station
running just the corresponding prefix, even on a false candidate. -/
theorem buffer_before {w : Word α} (pre : w <+: x) (inside : k*B+p.natAbs < w.length) :
    buffer C T x n G B b k p i = buffer C T w n G B b k p i := by
  induction k generalizing p i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at inside
    rw [buffer,buffer]
    dsimp only
    rw [← summary_before C _ pre inside]
    cases eq : summary C T x (k*B) (stamp n G (k*B)) B p i with
    | none => rfl
    | some z =>
      obtain ⟨z,e⟩ := z
      obtain ⟨q,j,le,tag⟩ := source C _ eq
      obtain ⟨place,slot⟩ := stamp_eq tag
      dsimp only
      rw [place,slot,ih (by omega)]

def Sparse (y : Word β) (lo span : ℕ) :=
  ∀ a h, lo ≤ a → a ≤ h → h ≤ a+span → h < y.length → (between C y a h).length ≤ 1

private theorem advance {v : Word E} {y : Word β} (old : between C y lo a <:+ v)
    (ah : a ≤ h) (lh : lo < h) (one : (between C y (max lo a) h).length ≤ 1)
    (room : (between C y lo h).length ≤ b) :
    between C y lo h <:+ recent b (v ++ (between C y a h).getLast?.toList) := by
  apply recent_suffix _ room
  rcases le_total lo a with le|le
  · rw [max_eq_right le] at one
    rw [singleton one,← join C y le ah]
    obtain ⟨u,rfl⟩ := old
    exact ⟨u,List.append_assoc .. |>.symm⟩
  rw [max_eq_left le] at one
  rw [← join C y le lh.le,List.getLast?_append]
  apply List.suffix_append_of_suffix
  generalize between C y lo h = l at one ⊢
  cases l with
  | nil => exact List.nil_suffix
  | cons c t =>
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at one; omega)
    exact List.suffix_refl _

theorem cost_prefix {y : Word β} (ah : a ≤ h) (lo : ℕ) :
    (between C y lo a).length ≤ (between C y lo h).length := by
  rcases le_total lo a with le|le
  · rw [← join C y le ah,List.length_append]
    omega
  rw [between_empty _ _ le]
  exact Nat.zero_le _

section Retained

variable {U : Reader α β} {A : Advice α β}
    {j : U.Slot} (observer : CellAutomaton (Option (α × β)) (Option E))

/-- Only the mathematical proof uses the free hit. The buffer used
in the conclusion runs on the raw input with a fixed finite observer. -/
theorem recorded (cost : Bounds U D) (confined : ¬Far U A G x)
    (margin : D+D*B ≤ lo) (high : 31*x.length+50*(D*B) ≤ 50*lo)
    (rare : Sparse observer (A.retainInput x) lo (D*B))
    (inside : k*B+p.natAbs < x.length)
    (hit : Holds U x (k*B) p j h (A.retainInput x)) (len : h < x.length)
    (room : (between observer (A.retainInput x) lo h).length ≤ b) :
    between observer (A.retainInput x) lo h <:+ buffer observer U x x.length G B b k p j := by
  induction k generalizing p j h with
  | zero =>
    rw [Nat.zero_mul] at hit
    have := initial cost hit
    rw [between_empty _ _ (by omega)]
    exact List.nil_suffix
  | succ k ih =>
    by_cases past : h ≤ lo
    · rw [between_empty _ _ past]
      exact List.nil_suffix
    rw [Nat.succ_mul] at hit inside
    obtain ⟨q,i,a,early,ah,spent,prev,eq⟩ := summary_hit observer (stamp x.length G (k*B))
      cost (start := k*B) (k := B) hit (by omega)
    have live : x.length ≤ k*B+q.natAbs+G := by
      by_contra! bad
      exact confined ⟨_,q,i,a,bad,by omega,prev⟩
    obtain ⟨z,tag⟩ := stamped i live (by omega)
    obtain ⟨place,slot⟩ := stamp_eq tag
    have old := ih (by omega : k*B+q.natAbs < x.length) prev (by omega)
      ((cost_prefix observer ah lo).trans room)
    rw [buffer]
    dsimp only
    rw [eq,tag]
    simp only [Option.map_some,place,slot]
    apply advance observer old ah (by omega) _ room
    exact rare _ _ (le_max_left ..) (by omega) (by omega) (by rw [advice_len]; exact len)

end Retained
end CellularAutomata.UniformLocal.Pace.Packing
