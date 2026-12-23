import CellularAutomata.proofs.uniform_local.packing.dividers

/-!
# From one-bit station outputs to the rolling pages

Within a group, a station only knows its own short name. The one-hot
index determines how much of that name to retain. A reference back
through a different physical copy uses the terminal of that shorter
name in the preceding page. This works for spurious reports too.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Station

variable {α β E σ : Type} {G : ℕ}

def hot (j i : Fin G) := decide (j = i)

abbrev Reading (σ E : Type) := Option (Hint σ × Option E)

def decode (r : Fin G → Reading σ E) : Option (Address σ G × Option E) := do
  let j ← (List.finRange G).find? fun i => (r i).any fun e => e.1.1
  let e ← r j
  return ((j,e.1.2),e.2)

private theorem one_hot (v : Option (Address σ G × Option E)) :
    decode (fun j => v.map fun e => ((hot j e.1.1,e.1.2),e.2)) = v := by
  cases v with
  | none => simp [decode]
  | some e =>
    obtain ⟨⟨k,s⟩,a⟩ := e
    have hit : (List.finRange G).find? (fun j => hot j k) = some k := by
      cases h : (List.finRange G).find? (fun j => hot j k) with
      | none =>
        have miss := List.find?_eq_none.mp h k (List.mem_finRange _)
        simp [hot] at miss
      | some j =>
        have eq := List.find?_some h
        rw [of_decide_eq_true eq]
    simp [decode,hit]

abbrev Page (σ E : Type) := Word Bool → Bool → σ → Word E
abbrev Feed (G : ℕ) (σ E : Type) := ℕ → Word Bool → Bool → σ → Fin G → Reading σ E

def page (b : ℕ) (input : Feed G σ E) : ℕ → Page σ E
  | 0,_,_,_ => []
  | k+1,v,sign,i =>
    match decode (input k v sign i) with
    | none => []
    | some (z,event) =>
      let u := v.take (G-z.1.val)
      recent b (page b input k u z.2.1 z.2.2 ++ event.toList)

theorem page_size (b : ℕ) (input : Feed G σ E) (k v sign i) :
    (page b input k v sign i).length ≤ b := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [page]
    split <;> simp only [recent,List.length_drop,List.length_nil] <;> omega

variable (C : CellAutomaton (Option β) (Option E)) (T : Table (Option α) (Option β))
    (w : Word α) (f : Bool → α) (n G B : ℕ) (input : Feed G T.Slot E)

def Delivers :=
  ∀ (k : ℕ) (v : Word Bool), v.length ≤ G → (k+1)*B < w.length+v.length →
    ∀ sign i j,
      let x := w ++ v.map f
      let p := side x.length ((k+1)*B) sign
      input k v sign i j =
        (summary C T x (k*B) (stamp n G (k*B)) B p i).map fun e =>
          (project T G (hot j) e.1,e.2)

variable {T w f n G B input}

private theorem side_length {t l : ℕ} (le : t < l) (sign : Bool) :
    t+(side l t sign).natAbs+1 = l := by
  cases sign <;> simp [side] <;> omega

private theorem recover {t G n : ℕ} {q : ℤ} {i : σ} {z : Address σ G}
    (hit : stamp n G t q i = some z) :
    t+q.natAbs+1 = n-z.1.val ∧ q = side (t+q.natAbs+1) t z.2.1 ∧ z.2.2 = i := by
  rw [stamp] at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    refine ⟨?_,?_,rfl⟩
    · dsimp; omega
    simp only [side,decide_eq_true_eq]
    split <;> omega
  contradiction

theorem delivers (size : w.length+G = n) (h : Delivers C T w f n G B input) (b k : ℕ)
    (v : Word Bool) (bits : v.length ≤ G) (live : k*B < w.length+v.length) (sign i) :
    let x := w ++ v.map f
    page b input k v sign i = buffer C T x n G B b k (side x.length (k*B) sign) i := by
  induction k generalizing v sign i with
  | zero => rfl
  | succ k ih =>
    let x := w ++ v.map f
    let p := side x.length ((k+1)*B) sign
    have endAt : (k+1)*B+p.natAbs+1 = x.length :=
      side_length (by simpa [x]) _
    have read : decode (input k v sign i) =
        summary C T x (k*B) (stamp n G (k*B)) B p i := by
      rw [show input k v sign i = _ from funext (h k v bits live sign i)]
      exact one_hot _
    change page b input (k+1) v sign i = buffer C T x n G B b (k+1) p i
    rw [page,read,buffer]
    dsimp only
    cases hit : summary C T x (k*B) (stamp n G (k*B)) B p i with
    | none => rfl
    | some pair =>
      obtain ⟨z,event⟩ := pair
      obtain ⟨q,j,le,sourceTag⟩ := source C _ hit
      obtain ⟨index,place,slot⟩ := recover sourceTag
      have pos := (stamp_eq sourceTag).1
      let u := v.take (G-z.1.val)
      let y := w ++ u.map f
      have name : x.length = w.length + v.length := by simp [x]
      rw [Nat.succ_mul] at endAt
      have len : y.length = k*B+q.natAbs+1 := by
        simp only [y,u,List.length_append,List.length_map,List.length_take]
        omega
      have pre : y <+: x := (List.prefix_append_right_inj w).mpr
        ((List.take_prefix (G-z.1.val) v).map f)
      have short : u.length ≤ G := (List.length_take_le ..).trans (Nat.sub_le ..)
      have old := ih u short (by simp only [y,List.length_append,List.length_map] at len;omega)
        z.2.1 j
      change page b input k u _ _ = buffer _ _ y _ _ _ _ _ (side y.length _ _) j at old
      rw [len,← place] at old
      dsimp only
      rw [pos,slot,buffer_before C pre (by omega),← old]

end CellularAutomata.UniformLocal.Pace.Packing.Station
