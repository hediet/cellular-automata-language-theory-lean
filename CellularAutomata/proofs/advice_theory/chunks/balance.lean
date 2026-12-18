import CellularAutomata.proofs.advice_theory.broadcast_language_classification
import Mathlib.Data.Int.Interval

/-!
# Checking the total length of unchecked chunks in real time

Subtract one from each chunk size. At space `p` and time `t` maintain
the sum through input position `p+t`, minus `10*b*p`, clipped at `±7*b`.
Here `b` bounds the absolute weight of a letter. When the center has
saturated, a neighbor still has an accurate value on the side where it
is needed. The first round locates the origin using the left exterior.
-/

namespace CellularAutomata.Chunks.Balance

open CellAutomaton

variable {X Γ : Type} (f : X → Word Γ) (b : ℕ)

private abbrev Gauge (b : ℕ) := ↥(Finset.Icc (-7*(b:ℤ)) (7*b))

private def clip (s : ℤ) : Gauge b :=
  ⟨max (-7*(b:ℤ)) (min (7*b) s),Finset.mem_Icc.mpr (by omega)⟩

private instance : Alphabet (Gauge b) where
  inh := ⟨clip b 0⟩

private def update (l m r : Gauge b) (x y : ℤ) : Gauge b :=
  if m.val = 7*b then clip b (r.val + 10*b)
  else if m.val = -7*b then clip b (l.val - 10*b + x + y)
  else clip b (m.val + y)

private theorem update_eq (a x y : ℤ) (hx : -↑b ≤ x ∧ x ≤ b) (hy : -↑b ≤ y ∧ y ≤ b) :
    update b (clip b (a-x+10*b)) (clip b a) (clip b (a+y-10*b)) x y =
      clip b (a+y) := by
  unfold update
  apply Subtype.ext
  split_ifs <;> simp only [clip] at * <;> omega

private def weight : Option X → ℤ
  | none => 0
  | some a => ((f a).length : ℤ) - 1

private def sum (w : Word X) (i : ℤ) : ℤ :=
  ((w.take i.toNat).flatMap f).length - (i.toNat : ℤ)

private theorem add (w : Word X) (i : ℤ) (hi : i < w.length) :
    sum f w (i+1) = sum f w i + weight f (word_to_config w i) := by
  by_cases h : 0 ≤ i
  · have inside : i.toNat < w.length := by omega
    rw [← Int.toNat_of_nonneg h,word_to_config_natcast_eq inside,weight]
    simp only [sum,Int.toNat_natCast,show ((i.toNat:ℤ)+1).toNat = i.toNat+1 by omega,
      List.take_succ_eq_append_getElem inside,List.flatMap_append,List.flatMap_singleton,
      List.length_append]
    omega
  · simp [word_to_config,show (i+1).toNat = 0 by omega,show i.toNat = 0 by omega,
      sum,weight,show ¬0 ≤ i by omega]

variable (pos : 0 < b) (bound : ∀ a, (f a).length ≤ b)

include pos bound in
private theorem small (a : Option X) : -(b:ℤ) ≤ weight f a ∧ weight f a ≤ b := by
  cases a with
  | none => rw [weight];omega
  | some x => have := bound x;rw [weight];omega

include pos bound in
private theorem size (w : Word X) (i : ℤ) (hi : i ≤ w.length) :
    -(b:ℤ)*i.toNat ≤ sum f w i ∧ sum f w i ≤ b*(i.toNat:ℤ) := by
  suffices ∀ n : ℕ, n ≤ w.length → -(b:ℤ)*n ≤ sum f w n ∧ sum f w n ≤ b*(n:ℤ) by
    simpa only [sum,Int.toNat_natCast] using this i.toNat (by omega)
  intro n
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    intro hn
    have := ih (by omega)
    have := small f b pos bound (word_to_config w n)
    rw [Nat.cast_succ,add f w _ (by omega),mul_add,mul_add]
    omega

private def initial (l m r : Option X) : Gauge b :=
  if m.isNone then clip b (7*b)
  else if l.isNone then clip b (weight f m + weight f r)
  else clip b (-7*b)

include pos bound in
private theorem init (w : Word X) (p : ℤ) (hi : p+2 ≤ w.length) :
    initial f b (word_to_config w (p-1)) (word_to_config w p) (word_to_config w (p+1)) =
      clip b (sum f w (p+2) - 10*b*p) := by
  have estimates := size f b pos bound w (p+2) hi
  rcases lt_trichotomy p 0 with neg|rfl|positive
  · have none : word_to_config w p = none := by simp [word_to_config,not_le.mpr neg]
    have s := mul_le_mul_of_nonneg_left (show ((p+2).toNat:ℤ) ≤ 1 by omega) (Int.natCast_nonneg b)
    have q := mul_le_mul_of_nonneg_left (show p ≤ -1 by omega) (Int.natCast_nonneg b)
    rw [initial,none,Option.isNone_none,ite_eq_left rfl]
    have h : 7*(b:ℤ) ≤ sum f w (p+2) - 10*b*p := by linarith
    apply Subtype.ext
    simp only [clip]
    omega
  · have a := add f w 0 (by omega)
    have c := add f w 1 (by omega)
    have z : sum f w 0 = 0 := by simp [sum]
    rw [zero_add] at a
    have inside : (word_to_config w 0).isNone = false := by
      simp [word_to_config,show 0 < w.length by omega]
    simp only [initial,inside,show word_to_config w (0-1) = none by simp [word_to_config],
      Option.isNone_none,Bool.false_eq_true,ite_true,ite_false,zero_add,mul_zero,sub_zero]
    rw [show (2:ℤ) = 1+1 by rfl,c,a,z,zero_add]
  · have some (i : ℤ) (lo : 0 ≤ i) (up : i < w.length) :
        (word_to_config w i).isNone = false := by simp [word_to_config,lo,up]
    simp only [initial,some p (by omega) (by omega),some (p-1) (by omega) (by omega),
      Bool.false_eq_true,ite_false]
    have s := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ p by omega) (Int.natCast_nonneg b)
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ p+2)] at estimates
    have h : sum f w (p+2) - 10*b*p ≤ -7*b := by linarith
    apply Subtype.ext
    simp only [clip]
    omega

variable [Alphabet X]

private def ca : CArtTransducer X ℤ where
  Q := Option X × Option (Gauge b)
  embed a := (a,none)
  δ l m r := (r.1,some (match m.2 with
    | none => initial f b l.1 m.1 r.1
    | some s => update b (l.2.getD default) s (r.2.getD default)
        (weight f m.1) (weight f r.1)))
  project s := s.2.elim (weight f s.1) Subtype.val

private theorem stream (w : Word X) (t : ℕ) (p : ℤ) :
    ((ca f b).nextt w t p).1 = word_to_config w (p+t) := by
  induction t generalizing p with
  | zero => rw [Nat.cast_zero,add_zero];rfl
  | succ t ih =>
    rw [nextt_succ,next_apply]
    exact (ih (p+1)).trans (by rw [show p+1+t = p+↑(t+1 : ℕ) by omega])

include pos bound in
private theorem run (w : Word X) (t : ℕ) (p : ℤ) (hi : p+t+2 ≤ w.length) :
    ((ca f b).nextt w (t+1) p).2 = some (clip b (sum f w (p+t+2) - 10*b*p)) := by
  induction t generalizing p with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    exact congrArg some (init f b pos bound w p (by omega))
  | succ t ih =>
    let row := (ca f b).nextt w (t+1)
    let k := p+t+1
    let a := sum f w (k+1) - 10*b*p
    let x := weight f (word_to_config w k)
    let y := weight f (word_to_config w (k+1))
    have l : sum f w (p-1+t+2) - 10*b*(p-1) = a-x+10*b := by
      unfold a x
      rw [show p-1+t+2 = k by unfold k;omega,add f w k (by unfold k;omega)]
      ring
    have r : sum f w (p+1+t+2) - 10*b*(p+1) = a+y-10*b := by
      unfold a y
      rw [show p+1+t+2 = k+1+1 by unfold k;omega,add f w (k+1) (by unfold k;omega)]
      ring
    have s : sum f w (p+↑(t+1 : ℕ)+2) - 10*b*p = a+y := by
      unfold a y
      rw [show p+↑(t+1 : ℕ)+2 = k+1+1 by unfold k;omega,add f w (k+1) (by unfold k;omega)]
      ring
    rw [nextt_succ _ _ (t+1),next_apply,s]
    change some (match (row p).2 with
      | none => initial f b (row (p-1)).1 (row p).1 (row (p+1)).1
      | some u => update b ((row (p-1)).2.getD default) u ((row (p+1)).2.getD default)
          (weight f (row p).1) (weight f (row (p+1)).1)) = _
    unfold row
    rw [ih p (by omega),ih (p-1) (by omega),ih (p+1) (by omega),l,r,
      stream,stream,stream,show p+↑(t+1 : ℕ) = k by unfold k;omega,
      show p+1+↑(t+1 : ℕ) = k+1 by unfold k;omega,show p+t+2 = k+1 by unfold k;omega]
    exact congrArg some (update_eq b a x y (small f b pos bound _) (small f b pos bound _))

private theorem test_rt (P : ℤ → Prop) [DecidablePred P]
    (sat : ∀ b > 0, ∀ z, P (clip b z).val ↔ P z) :
    {w : Word X | P ((w.flatMap f).length - (w.length : ℤ))} ∈ ℒ (CA_rt X) := by
  let B := 1 + Finset.univ.sup (fun x => (f x).length)
  have width (x) : (f x).length ≤ B :=
    (Finset.le_sup (f := fun x => (f x).length) (Finset.mem_univ x)).trans (Nat.le_add_left ..)
  have hb : 0 < B := Nat.add_pos_left Nat.one_pos _
  refine ℒ_CA_rt_iff.mpr ⟨toRtCa ((ca f B).map_project (fun z => decide (P z))),?_⟩
  ext w
  rw [CA_rt_L_iff,Set.mem_ofPred_eq]
  change decide (P ((((ca f B).nextt w (w.length-1) 0).2).elim
    (weight f (((ca f B).nextt w (w.length-1) 0).1)) Subtype.val)) = true ↔ _
  rw [decide_eq_true_eq]
  rcases w with _|⟨x,_|⟨y,w⟩⟩
  · change P 0 ↔ _
    simp
  · change P (weight f (some x)) ↔ _
    simp [weight]
  · have steps := run f B hb width (x::y::w) w.length 0 (by simp;omega)
    rw [show (x::y::w).length - 1 = w.length+1 by simp,steps]
    have endIndex : ((w.length:ℤ)+2).toNat = (x::y::w).length := by simp;omega
    rw [Option.elim_some,mul_zero,sub_zero,zero_add,sum,endIndex,List.take_length]
    exact sat B hb _

theorem length_rt : {w : Word X | (w.flatMap f).length = w.length} ∈ ℒ (CA_rt X) := by
  simpa only [sub_eq_zero, Int.ofNat_inj] using
    test_rt f (· = 0) (by intros; simp only [clip]; omega)

theorem length_ge_rt : {w : Word X | w.length ≤ (w.flatMap f).length} ∈ ℒ (CA_rt X) := by
  simpa only [sub_nonneg, Int.ofNat_le] using
    test_rt f (0 ≤ ·) (by intros; simp only [clip]; omega)

end CellularAutomata.Chunks.Balance
