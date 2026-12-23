import CellularAutomata.proofs.advice_theory.chunks.fans
import CellularAutomata.proofs.advice_theory.chunks.singles
import CellularAutomata.proofs.uniform_local.packing.rectangle

/-!
# Printing the data marks of a rectangle

Enumerate only the first `G` rows. On the row with `s` high bits
remaining, print `2^(s-1)` pairs of runs of length `2^(k-s)`.
All powers on a row use the same `2^k` budget. No low-bit name
needs to be materialized for each packet.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {X A B : Type} {J : ℕ → List X} {r : X → Rectangle}

namespace Header

theorem blocks (w n : ℕ) (f : ℕ → A) :
    (List.range (w*n)).map f =
      (List.range n).flatMap fun i => (List.range w).map fun j => f (w*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,List.range_add,List.map_append,List.map_map,List.range_succ,
      List.flatMap_append,List.flatMap_singleton,ih]
    rfl

private theorem copies {n : ℕ} {f : ℕ → A} {a : A} (same : ∀ i < n, f i = a) :
    (List.range n).map f = List.replicate n a := by
  simpa only [List.map_const',List.length_range] using
    List.map_congr_left (l := List.range n) (f := f) (g := fun _ => a)
      (fun i hi => same i (List.mem_range.mp hi))

private theorem digit (i k j : ℕ) (lt : i < k) :
    (digits k j)[i]? = some (decide (j / 2^i % 2 = 1)) := by
  induction i generalizing k j with
  | zero => cases k with
    | zero => omega
    | succ k => simp [digits]
  | succ i ih => cases k with
    | zero => omega
    | succ k =>
      rw [digits,List.getElem?_cons_succ,ih _ _ (by omega),Nat.div_div_eq_div_mul,← pow_succ']

private def stripe (k s : ℕ) :=
  let w := 2^(k-s)
  (List.replicate (2^(s-1)) (List.replicate w false ++ List.replicate w true)).flatten

private theorem stripe_eq {k s : ℕ} (pos : 0 < s) (le : s ≤ k) :
    (List.range (2^k)).map (fun j => decide (j / 2^(k-s) % 2 = 1)) = stripe k s := by
  let w := 2^(k-s)
  have live : 0 < w := by unfold w; positivity
  have eq : 2^k = w*2*2^(s-1) := by
    rw [show w*2 = 2^(k-s+1) from (pow_succ ..).symm,← pow_add,
      show k-s+1+(s-1) = k by omega]
  rw [eq,blocks,List.flatMap_def]
  unfold stripe
  congr 1
  apply copies
  intro i _
  have split : List.range (w*2) = List.range w ++ (List.range w).map (w+·) := by
    rw [mul_two,List.range_add]
  rw [split,List.map_append,List.map_map]
  congr 1
  · apply copies
    intro j hj
    change decide ((w*2*i+j)/w % 2 = 1) = false
    rw [Nat.mul_assoc,Nat.mul_add_div live,Nat.div_eq_of_lt hj]
    simp
  apply copies
  intro j hj
  change decide ((w*2*i+(w+j))/w % 2 = 1) = true
  rw [Nat.mul_assoc,Nat.mul_add_div live,Nat.add_div_left _ live,Nat.div_eq_of_lt hj]
  simp

private theorem tags_eq {u : Rectangle} (ok : u.Valid) :
    (List.range u.width).map u.tag =
      (List.range u.G).flatMap (fun i => stripe u.k (u.G-i)) ++
      List.replicate (2^u.k*(u.L-u.G)) false := by
  have group := ok.group
  have live : 0 < 2^u.k := by positivity
  have split : u.width = 2^u.k*u.G + 2^u.k*(u.L-u.G) := by
    rw [Rectangle.width,← Nat.mul_add,Nat.add_sub_of_le group.2]
  rw [split,List.range_add,List.map_append,List.map_map,blocks]
  congr 1
  · refine List.flatMap_congr fun i hi => ?_
    have row := List.mem_range.mp hi
    rw [← stripe_eq (by omega) (by omega)]
    refine List.map_congr_left fun j hj => ?_
    have lt := List.mem_range.mp hj
    simp only [Rectangle.tag,List.getElem?_drop,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,
      Nat.mul_add_div live,Nat.div_eq_of_lt lt,Nat.add_zero,
      digit _ _ _ (show u.k-u.G+i < u.k by omega),Option.getD_some,
      show u.k-(u.G-i) = u.k-u.G+i by omega]
  apply copies
  intro j _
  simp only [Function.comp_apply,Rectangle.tag,List.getElem?_drop,Nat.mul_add_div live]
  rw [List.getElem?_eq_none (by
    rw [digits_length,← Nat.add_assoc,Nat.sub_add_cancel group.1]
    exact Nat.le_add_right ..)]
  rfl

private theorem stripes {k s : X → ℕ} (bits : Meter J k) (rest : Meter J s)
    (space : Meter J fun x => 2^k x) (le : ∀ x, s x ≤ k x) :
    Frames J fun x => stripe (k x) (s x) := by
  have run := (bits.sub rest).pow space fun _ =>
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans (Nat.le_succ _)
  have count := (rest.sub (rest.const 1)).pow space fun x =>
    (Nat.pow_le_pow_right (by decide) ((Nat.sub_le ..).trans (le x))).trans (Nat.le_succ _)
  refine ((run.fill false).append (run.fill true)).copies count ((space.fits.mul 2).mono ?_)
  intro x
  have small := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show s x-1+(k x-s x) ≤ k x by have := le x; omega)
  rw [pow_add] at small
  rw [List.length_append,List.length_replicate,List.length_replicate,Nat.mul_add]
  omega

private theorem tags (ok : ∀ x, (r x).Valid)
    (d : Meter J fun x => (r x).d) (k : Meter J fun x => (r x).k)
    (L : Meter J fun x => (r x).L) (G : Meter J fun x => (r x).G) :
    Frames J fun x => (List.range (r x).width).map (r x).tag := by
  have power := k.pow d fun x => (Rectangle.dimensions (ok x)).2.2.trans (Nat.le_succ _)
  have budget : Fits J fun x => 2^(r x).k*(r x).L := d.fits.mono fun x => by
    have := (ok x).left
    have := (ok x).right
    have := (Rectangle.dimensions (ok x)).1
    change (r x).width ≤ (r x).d
    omega
  have active : Fits J fun x => (r x).G*2^(r x).k := budget.mono fun x => by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (ok x).group.2
  let g (x : X) := (r x).G
  have count (x) : (indices g x).length = (r x).G := by simp [indices,g]
  have short (x) : (r x).G ≤ 2^(r x).k := (ok x).group.1.trans Nat.lt_two_pow_self.le
  have scatter {a : X → ℕ} (m : Meter J a) (le : ∀ x, a x ≤ 2^(r x).k) :
      Meter (rows J (indices g)) fun i => a i.1 := by
    refine m.scatter G (active.mono fun x => Nat.mul_le_mul_left _ (le x)) count ?_
    intro x y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    rfl
  have ix := G.indices (active.mono fun x => Nat.mul_le_mul_left _ (short x))
  have printed := stripes (scatter k fun _ => Nat.lt_two_pow_self.le)
    ((scatter G short).sub ix) (scatter power fun _ => le_rfl)
    (fun i => (Nat.sub_le ..).trans (ok i.1).group.1)
  have first := printed.join (by simpa only [count] using G)
  have last := power.mul (L.sub G) (budget.mono fun _ => Nat.mul_le_mul_left _ (Nat.sub_le ..))
  refine (first.append (last.fill false)).congr fun x => ?_
  rw [tags_eq (ok x)]
  simp only [indices,List.flatMap_map,g]

private theorem spread [Alphabet A] [Alphabet B] {f : X → Word A}
    (h : Frames J f) (p : A → Word B) : Frames J fun x => (f x).flatMap p := by
  let write (a : Option A) := a.elim [none] (fun i => (p i).map some)
  refine (h.pack.flatMap write).congr fun b => ?_
  simp [List.flatMap_assoc,List.flatMap_map,List.map_flatMap,Function.comp_def,enclose,write]

theorem marks (ok : ∀ x, (r x).Valid)
    (d : Meter J fun x => (r x).d) (k : Meter J fun x => (r x).k)
    (L : Meter J fun x => (r x).L) (G : Meter J fun x => (r x).G) :
    Frames J fun x => (List.range (12*(r x).width)).map fun i => some ((r x).tag (i/12)) := by
  refine (spread (tags ok d k L G) fun b => List.replicate 12 (some b)).congr fun x => ?_
  rw [List.flatMap_map,blocks]
  symm
  refine List.flatMap_congr fun i _ => ?_
  apply copies
  intro j hj
  rw [Nat.mul_add_div (by decide : 0 < 12),Nat.div_eq_of_lt hj,Nat.add_zero]

end Header
end CellularAutomata.Advice.Unary
