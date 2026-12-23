import CellularAutomata.proofs.uniform_local.packing.routes

/-!
# Finding a common time interval for tall right paths

Launch at the first crossing of each of a linear number of spaced
levels. The levels are distinct on one line, and the entire payload
stays visible a full bin length on either side of every launch.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open MovingCuts Classical

variable {α β ι : Type} {T : Table (Option α) (Option β)}
    {w : Word α} {D t H n m : ℕ} {y : Word β}

def scale (D : ℕ) := 100*(D+1)

def Early (T : Table (Option α) (Option β)) (w : Word α) (n : ℕ) (y : Word β) :=
  y.length = n ∧ ∃ t p i h, t + Int.natAbs p < w.length ∧ 3*n ≤ 5*h ∧ Holds T w t p i h y

structure Clear (T : Table (Option α) (Option β)) (w : Word α) (n D m : ℕ)
    (y : Word β) (r : Route T.Slot) (a : ℕ) : Prop where
  time : m ≤ a ∧ a < n
  high : D+D*m < r.level a
  speed : Walk (fun s => (r.site s).1) (a-m) (a+m)
  showAt : ∀ s, a-m ≤ s → s ≤ a+m →
    n ≤ 2*r.level s+1 ∧ Inside T w (s,r.site s) ∧ read T w (s,r.site s) = tip (r.level s) y

private theorem crossing {σ : Type} {r : Route σ} (ok : MotionOK r D t)
    {q : ℕ} (finish : q ≤ r.level t) :
    ∃ a ≤ t, q ≤ r.level a ∧ r.level a ≤ q+D := by
  have some : ∃ a, q ≤ r.level a := ⟨t,finish⟩
  refine ⟨Nat.find some,Nat.find_min' some finish,Nat.find_spec some,?_⟩
  have early := Nat.find_min' some finish
  cases e : Nat.find some with
  | zero => have := ok.start; omega
  | succ a =>
    have := Nat.find_min some (show a < Nat.find some by omega)
    have := ok.change a (by omega)
    omega

private theorem clear {r : Route T.Slot} (path : Follows T w r D t H false y)
    (limit : t < n) {a : ℕ} (time : a ≤ t)
    (high : D + D*m < r.level a) (full : n ≤ 2*(r.level a-D*m)+1)
    (later : r.level a + D*m ≤ H) (hd : 0 < D) :
    Clear T w n D m y r a := by
  have before : m ≤ a := by
    by_contra! small
    have := Nat.mul_le_mul_left D small.le
    have := path.motion.start
    have := path.motion.span (Nat.zero_le a) time
    rw [Nat.sub_zero] at this
    omega
  have after : a+m ≤ t := by
    by_contra! small
    have := Nat.mul_lt_mul_of_pos_left (show t-a < m by omega) hd
    have := path.motion.span time le_rfl
    rw [path.top] at this
    omega
  refine ⟨⟨before,by omega⟩,high,fun s _ hs => path.motion.speed s (Nat.zero_le _)
    (hs.trans_le after),?_⟩
  intro s lo hi
  have top := hi.trans after
  have seen : r.level a ≤ r.level s + D*m := by
    rcases le_total s a with le|le
    · exact (path.motion.span le time).2.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left D (by omega)) _)
    exact (path.motion.span le top).1.trans (Nat.le_add_right ..)
  exact ⟨by omega,path.exactAt s top (by omega)⟩

theorem launches [Alphabet α] [Alphabet β] (b : Bounds T D) (shorter : w.length ≤ n)
    (pos : 0 < m) (room : scale D*m ≤ n) (early : Early T w n y) :
    ∃ r, ∃ a : Fin m → ℕ, Function.Injective (fun j => r.level (a j)) ∧
      ∀ j, Clear T w n D m y r (a j) := by
  obtain ⟨_,t,p,i,H,inside,tall,hit⟩ := early
  obtain ⟨r,f,_⟩ := route b hit inside false
  have wide : 100*((D+1)*m) ≤ n := by rwa [← Nat.mul_assoc]
  have step : D+1 ≤ (D+1)*m := by
    simpa only [mul_one] using Nat.mul_le_mul_left (D+1) (show 1 ≤ m from pos)
  have hd : 0 < D := by
    by_contra! small
    have h := height b hit
    rw [show D = 0 by omega,zero_mul] at h
    omega
  let q (j : Fin m) := n/2 + 2*((D+1)*m) + (D+1)*j.val
  have bound (j : Fin m) : q j ≤ n/2 + 3*((D+1)*m) := by
    have := Nat.mul_le_mul_left (D+1) j.isLt.le
    unfold q
    omega
  choose a time lo hi using fun j =>
    crossing f.motion (q := q j)
      (by rw [f.top]; have := bound j; omega)
  have increasing : StrictMono (fun j => r.level (a j)) := by
    intro j k jk
    dsimp only
    have h := Nat.mul_le_mul_left (D+1) (show j.val+1 ≤ k.val from jk)
    rw [Nat.mul_succ] at h
    have := hi j
    have := lo k
    unfold q at *
    omega
  refine ⟨r,a,increasing.injective,fun j => ?_⟩
  have lower : n/2 + 2*((D+1)*m) ≤ r.level (a j) := (Nat.le_add_right ..).trans (lo j)
  have upper := (hi j).trans (Nat.add_le_add_right (bound j) D)
  have share : D*m ≤ (D+1)*m := Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact clear f (by omega) (time j) (by omega) (by omega) (by omega) hd

private theorem bin {ι : Type} (S : Finset (Launch ι)) {b : ℕ} (pos : 0 < b)
    (width : 0 < m) (early : ∀ a ∈ S, a.1 < b*m) :
    ∃ v, ∃ A ⊆ S, S.card ≤ b*A.card ∧ ∀ a ∈ A, v ≤ a.1 ∧ a.1 ≤ v+m := by
  let key (a : Launch ι) := a.1 / m
  let block (i : ℕ) := S.filter fun a => key a = i
  obtain ⟨i,_,top⟩ := Finset.exists_max_image (Finset.range b) (fun j => (block j).card)
    ⟨0,Finset.mem_range.mpr pos⟩
  refine ⟨i*m,block i,Finset.filter_subset ..,?_,?_⟩
  · have h := Finset.card_le_mul_card_image_of_maps_to (s := S) (t := Finset.range b)
      (f := key) (fun a ha => Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul width).mpr (early a ha))) _ top
    rwa [Finset.card_range,Nat.mul_comm] at h
  intro a ha
  have eq := (Finset.mem_filter.mp ha).2
  have low : key a * m ≤ a.1 := Nat.div_mul_le_self ..
  have high : a.1 < (key a+1)*m :=
    (Nat.div_lt_iff_lt_mul width).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul,one_mul,eq] at high
  exact ⟨eq ▸ low,high.le⟩

def bins (D : ℕ) := 2*scale D

theorem wide_enough (le : scale D ≤ n) : n ≤ bins D*(n/scale D) := by
  have pos : 0 < scale D := by unfold scale; omega
  have below : n < (n/scale D+1)*scale D :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have multi : 1 ≤ n/scale D := (Nat.le_div_iff_mul_le pos).mpr (by simpa)
  rw [Nat.add_mul,one_mul,Nat.mul_comm (n/scale D)] at below
  have := Nat.mul_le_mul_left (scale D) multi
  rw [mul_one] at this
  unfold bins
  rw [Nat.mul_assoc]
  omega

theorem common_bin [Alphabet α] [Alphabet β] [Fintype ι] (b : Bounds T D)
    (shorter : w.length ≤ n) (le : scale D ≤ n) (words : ι → Word β)
    (early : ∀ i, Early T w n (words i)) :
    let m := n/scale D
    ∃ r : ι → Route T.Slot, ∃ v, ∃ A : Finset (Launch ι),
      n*Fintype.card ι ≤ bins D*bins D*A.card ∧
      (∀ a ∈ A, v ≤ a.1 ∧ a.1 ≤ v+m ∧ Clear T w n D m (words a.2) (r a.2) a.1) ∧
      ∀ a ∈ A, ∀ c ∈ A, a.2 = c.2 → (r a.2).level a.1 = (r c.2).level c.1 → a = c := by
  intro m
  have pos : 0 < m := Nat.div_pos le (by unfold scale; omega)
  choose r a inj safe using fun i => launches b shorter pos (Nat.mul_div_le n (scale D)) (early i)
  let launch (z : Fin m × ι) : Launch ι := (a z.2 z.1,z.2)
  let S := Finset.univ.image launch
  have size : S.card = m*Fintype.card ι := by
    have one : Function.Injective launch := by
      rintro ⟨j,i⟩ ⟨k,l⟩ eq
      simp only [launch,Prod.mk.injEq] at eq
      obtain ⟨eq,rfl⟩ := eq
      exact Prod.ext (inj i (congrArg (r i).level eq)) rfl
    rw [Finset.card_image_of_injective _ one,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  have wide : n ≤ bins D*m := wide_enough le
  obtain ⟨v,A,sub,many,all⟩ := bin S (by unfold bins scale; omega : 0 < bins D) pos (by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact (safe j.2 j.1).time.2.trans_le wide)
  refine ⟨r,v,A,?_,?_,?_⟩
  · rw [size] at many
    apply (Nat.mul_le_mul_right _ wide).trans
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ many
  · intro z hz
    refine ⟨(all _ hz).1,(all _ hz).2,?_⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (sub hz)
    exact safe j.2 j.1
  intro z hz u hu
  obtain ⟨⟨j,i⟩,_,rfl⟩ := Finset.mem_image.mp (sub hz)
  obtain ⟨⟨k,l⟩,_,rfl⟩ := Finset.mem_image.mp (sub hu)
  change i = l → (r i).level (a i j) = (r l).level (a l k) → _
  rintro rfl eq
  rw [inj i eq]

end CellularAutomata.UniformLocal.Pace.Packing
