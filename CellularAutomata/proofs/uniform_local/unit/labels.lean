import CellularAutomata.proofs.uniform_local.queries.hit

/-!
# Forcing the two ends of a target cone

Use two independent labels, on the first and last `2*m` letters.
Away from one end, a cell at time `m` sees only a raw window and a
shift of the *other* label. Choose the label alphabet before the table,
then `m` after its slot count is known. One pair works for all raw words,
even if a bounded number of colors at the inside edges are lost.
-/

namespace CellularAutomata.UniformLocal.UnitRate

variable {α Γ : Type}

abbrev Color (α : Type) := Option α × Fin 16
abbrev Input (α : Type) := α × Color α × Color α
abbrev Target (α Γ : Type) := Input α × Γ
abbrev Ink (α : Type) (m : ℕ) := Fin (2*m) → Color α

variable {m : ℕ}

def tone (a : Ink α m) (i : ℤ) : Color α :=
  if h : 0 ≤ i ∧ i < ↑(2*m : ℕ) then a ⟨i.toNat,by omega⟩ else default

def paint (a b : Ink α m) (w : Word α) : Word (Input α) :=
  List.ofFn fun i : Fin w.length => (w[i],tone a i.val,tone b ((w.length:ℤ)-1-i.val))

@[simp] theorem length_paint (a b : Ink α m) (w : Word α) :
    (paint a b w).length = w.length := List.length_ofFn

@[simp] theorem erase_paint (a b : Ink α m) (w : Word α) :
    (paint a b w).map Prod.fst = w := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [paint]

private theorem local_run {σ β : Type} (T : Table (Option σ) (Option β))
    (u v : Word σ) (t : ℕ) (p q : ℤ)
    (same : ∀ i : ℤ, 0 ≤ i → i ≤ 2*(t:ℤ) →
      word_to_config u (p-t+i) = word_to_config v (q-t+i)) :
    T.run u t p = T.run v t q := by
  induction t generalizing p q with
  | zero =>
    have h := same 0 le_rfl (by simp)
    simp only [Nat.cast_zero,sub_zero,add_zero] at h
    exact congrArg T.beginCell h
  | succ t ih =>
    have step (d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1) :
        T.run u t (p+d) = T.run v t (q+d) := by
      apply ih
      intro i lo hi
      convert same (i+d+1) (by omega) (by omega) using 2 <;> omega
    simp only [Table.run,sub_eq_add_neg p,sub_eq_add_neg q,step (-1) (by decide),
      step 1 (by decide)]
    rw [show T.run u t p = T.run v t q by simpa using step 0 (by decide)]

private def shift (m : ℕ) (s : ℤ) : Fin (6*m+1) :=
  if h : -(2*(m:ℤ)) ≤ s ∧ s ≤ 4*(m:ℤ) then ⟨(s+2*m).toNat,by omega⟩
  else ⟨6*m,by omega⟩

private theorem shifted (a : Ink α m) (s j : ℤ) (hj : -2*(m:ℤ) ≤ j ∧ j ≤ 2*(m:ℤ)) :
    tone a (s+j) = tone a ((shift m s).val-2*(m:ℤ)+j) := by
  unfold shift
  split
  · congr 1
    dsimp
    omega
  · unfold tone
    dsimp only
    split_ifs <;> first | rfl | omega

private def window (w : Word α) (m : ℕ) (p : ℤ) (i : Fin (2*m+1)) :=
  word_to_config w (p-m+i.val)

private def offset (left : Bool) (w : Word α) (m : ℕ) (p : ℤ) :=
  shift m (if left then (w.length:ℤ)-1-(p-m) else p-m)

private def remote (left : Bool) (w : Word α) (m : ℕ) (p : ℤ) :=
  if left then 3*(m:ℤ) ≤ p else p+3*(m:ℤ) < w.length

private theorem painted_window (a b : Ink α m) (w : Word α) (p : ℤ)
    (left : Bool) (far : remote left w m p) (i : Fin (2*m+1)) :
    word_to_config (paint a b w) (p-m+i.val) =
      (window w m p i).map fun x =>
        let s := ((offset left w m p).val:ℤ)-2*m
        if left then (x,default,tone b (s-i.val)) else (x,tone a (s+i.val),default) := by
  let j : ℤ := p-m+i.val
  unfold window
  rw [word_to_config_apply,word_to_config_apply]
  by_cases inside : 0 ≤ j ∧ j < w.length
  · rw [dite_eq_left (by simpa only [length_paint] using inside),dite_eq_left inside,Option.map_some]
    simp only [paint,List.getElem_ofFn]
    cases left
    · change p+3*(m:ℤ) < w.length at far
      have off : tone b ((w.length:ℤ)-1-↑j.toNat) = default := by
        unfold tone j
        rw [dite_eq_right (by omega)]
      rw [off]
      exact congrArg (fun c => some (_,c,default)) (by
        rw [Int.toNat_of_nonneg inside.1]
        exact shifted a (p-m) i.val (by omega))
    · change 3*(m:ℤ) ≤ p at far
      have off : tone a j.toNat = default := by
        unfold tone j
        rw [dite_eq_right (by omega)]
      rw [off]
      have eq := shifted b ((w.length:ℤ)-1-(p-m)) (-↑i.val) (by omega)
      rw [show (w.length:ℤ)-1-↑j.toNat = w.length-1-(p-m)+(-↑i.val) by unfold j;omega]
      exact congrArg (fun c => some (_,default,c)) eq
  · rw [dite_eq_right (by simpa only [length_paint] using inside),dite_eq_right inside,Option.map_none]

private def block (left : Bool) (t : Term (Option (Target α Γ))) : Ink α m :=
  fun j => ((if left then t.payload else t.payload.reverse)[j.val]?).elim default
    fun z => if left then z.1.2.1 else z.1.2.2

variable (T : Table (Option (Input α)) (Option (Target α Γ)))

private def Bad (loss : ℕ) (z : Ink α m × Ink α m) :=
  ∃ (left : Bool) (w : Word α) (p : ℤ) (i : T.Slot), remote left w m p ∧
    ∀ j : Fin (2*m), j.val + 2*loss < 2*m →
      block left ((T.run (paint z.1 z.2 w) m p).2 i).close j = (if left then z.1 else z.2) j

private theorem growth (m : ℕ) (pos : 0 < m) : 2*(6*m+1) ≤ 16^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [pow_succ]
    by_cases h : m = 0
    · subst m;decide
    specialize ih (by omega)
    omega

variable [Alphabet α]

private theorem size (m loss : ℕ)
    (large : Fintype.card (T.Slot × Ink α loss) * Fintype.card (Option α) < m) :
    Fintype.card (Bool × Ink α m × Fin (6*m+1) × (Fin (2*m+1) → Option α) × T.Slot × Ink α loss) <
      Fintype.card (Ink α m × Ink α m) := by
  let n := Fintype.card (Option α)
  let r := Fintype.card T.Slot * (n*16)^(2*loss)
  simp only [Ink,Color,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at large
  have hn : 0 < n := Fintype.card_pos
  have factor : r*n < 16^m :=
    lt_of_lt_of_le large ((Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left (by decide) _))
  have small : 2*(6*m+1)*(r*n) < 16^(2*m) := by
    rw [two_mul m,pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt (growth m (by omega)) factor (by positivity)
  let k := (n*16)^(2*m)
  have pos : 0 < k := by unfold k; positivity
  simp only [Ink,Color,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
  change 2*(k*((6*m+1)*(n^(2*m+1)*r))) < k*k
  calc
    _ = k*(n^(2*m)*(2*(6*m+1)*(r*n))) := by ring
    _ < k*(n^(2*m)*16^(2*m)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left small (by positivity)) pos
    _ = k*k := by rw [← Nat.mul_pow]

private theorem choose_ink (m loss : ℕ)
    (large : Fintype.card (T.Slot × Ink α loss) * Fintype.card (Option α) < m) :
    ∃ z : Ink α m × Ink α m, ¬Bad T loss z := by
  classical
  by_contra! bad
  unfold Bad at bad
  choose left w p i far predicts using bad
  let other := fun z => if left z then z.2 else z.1
  let missing := fun z (j : Fin (2*loss)) =>
    tone (if left z then z.1 else z.2) ↑(2*m-2*loss+j.val)
  let code := fun z => (left z,other z,offset (left z) (w z) m (p z),
    window (w z) m (p z),i z,missing z)
  have inj : Function.Injective code := by
    intro x y eq
    simp only [code,Prod.mk.injEq] at eq
    obtain ⟨side,ink,shifted,raw,slot,rest⟩ := eq
    have run : T.run (paint x.1 x.2 (w x)) m (p x) = T.run (paint y.1 y.2 (w y)) m (p y) := by
      apply local_run
      intro j lo hi
      let k : Fin (2*m+1) := ⟨j.toNat,by omega⟩
      rw [show j = (k.val:ℤ) by dsimp [k];omega,
        painted_window _ _ _ _ _ (far x),painted_window _ _ _ _ _ (far y),raw,shifted,side]
      unfold other at ink
      rw [side] at ink
      cases h : left y <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at ink ⊢ <;> rw [ink]
    have hx : (if left x then x.1 else x.2) = (if left y then y.1 else y.2) := by
      funext j
      by_cases early : j.val + 2*loss < 2*m
      · rw [← predicts x j early,← predicts y j early,run,slot,side]
      let a : Fin (2*loss) := ⟨j.val-(2*m-2*loss),by omega⟩
      have late := congrFun rest a
      simp only [missing,show 2*m-2*loss+a.val = j.val by unfold a;dsimp;omega,
        tone,dite_eq_left (by omega : 0 ≤ (j.val:ℤ) ∧ (j.val:ℤ) < ↑(2*m : ℕ)),
        Int.toNat_natCast] at late
      exact late
    rw [side] at hx
    unfold other at ink
    rw [side] at ink
    cases h : left y <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at ink hx
    · exact Prod.ext ink hx
    · exact Prod.ext hx ink
  exact (size T m loss large).not_ge (Fintype.card_le_of_injective code inj)

private theorem trim {β : Type} (w : Word β) (t d : ℕ) (fits : d+2*t+1 ≤ w.length) :
    tip t (w.drop d) = tip t w := by
  induction t generalizing w with
  | zero =>
    simp only [tip,List.getLast?_eq_getElem?,List.length_drop,List.getElem?_drop]
    rw [show d+(w.length-d-1) = w.length-1 by omega]
  | succ t ih =>
    rw [tip,tip,List.dropLast_drop_eq_drop_dropLast,List.dropLast_drop_eq_drop_dropLast,
      ih _ (by simp only [List.length_dropLast];omega),
      ih _ (by rw [List.length_dropLast];omega),ih _ (by omega)]

private theorem payload {β : Type} (w : Word β) (t : ℕ) :
    (tip t w).payload = w.drop (w.length-(2*t+1)) := by
  by_cases fits : w.length ≤ 2*t+1
  · rw [tip_payload _ _ fits,Nat.sub_eq_zero_of_le fits,List.drop_zero]
  rw [← trim w t (w.length-(2*t+1)) (by omega),tip_payload _ _ (by rw [List.length_drop];omega)]

structure Anchors (a b : Ink α m) (loss : ℕ := 0) : Prop where
  left : ∀ {w : Word α} {u : Word (Target α Γ)} {p : ℤ} {i : T.Slot} {h : ℕ},
    u.map Prod.fst <+: paint a b w → 2*m ≤ u.length + 2*loss → u.length ≤ 2*h+1 →
    ((T.run (paint a b w) m p).2 i).close = tip h u → p < 3*(m:ℤ)
  right : ∀ {w : Word α} {y : Word (Target α Γ)} {p : ℤ} {i : T.Slot} {h : ℕ},
    y.map Prod.fst = paint a b w → 2*m ≤ y.length + 2*loss → m ≤ h+loss →
    ((T.run (paint a b w) m p).2 i).close = tip h y → (w.length:ℤ) ≤ p+3*m

theorem anchors_above (loss N : ℕ) :
    ∃ (m : ℕ) (a b : Ink α m), N < m ∧ Anchors T a b loss := by
  let m := N + Fintype.card (T.Slot × Ink α loss) * Fintype.card (Option α) + 1
  obtain ⟨⟨a,b⟩,good⟩ := choose_ink T m loss (by unfold m;omega)
  refine ⟨m,a,b,by unfold m;omega,?_,?_⟩
  · intro w u p i h pre lo hi exactTerm
    by_contra! far
    apply good
    refine ⟨true,w,p,i,far,?_⟩
    intro j early
    change block true ((T.run (paint a b w) m p).2 i).close j = a j
    rw [exactTerm]
    have hj : j.val < u.length := by omega
    have eq := List.prefix_iff_eq_take.mp pre
    have len := pre.length_le
    rw [List.length_map,length_paint] at len
    have read := congrArg (fun v => v[j.val]?) eq
    simp only [List.getElem?_map,List.length_map,List.getElem?_take,ite_eq_left hj,
      List.getElem?_eq_getElem hj,List.getElem?_eq_getElem (show j.val < (paint a b w).length by
        rw [length_paint];omega),Option.map_some,Option.some.injEq] at read
    simp only [block,ite_true,tip_payload h u hi,List.getElem?_eq_getElem hj,Option.elim_some,
      read,paint,List.getElem_ofFn,tone,dite_eq_left (by omega : 0 ≤ (j.val:ℤ) ∧
        (j.val:ℤ) < ↑(2*m : ℕ)),Int.toNat_natCast]
  · intro w y p i h first lo high exactTerm
    by_contra! far
    apply good
    refine ⟨false,w,p,i,far,?_⟩
    intro j early
    change block false ((T.run (paint a b w) m p).2 i).close j = b j
    rw [exactTerm]
    let d := y.length-(2*h+1)
    have hj : j.val < (y.drop d).reverse.length := by
      rw [List.length_reverse,List.length_drop]
      unfold d; omega
    have len := congrArg List.length first
    rw [List.length_map,length_paint] at len
    have read := congrArg (fun v => v[y.length-1-j.val]?) first
    simp only [List.getElem?_map,List.getElem?_eq_getElem (show y.length-1-j.val < y.length by
      omega),List.getElem?_eq_getElem (show y.length-1-j.val < (paint a b w).length by
        rw [length_paint];omega),Option.map_some,Option.some.injEq] at read
    simp only [block,Bool.false_eq_true,ite_false,payload]
    change ((y.drop d).reverse[j.val]?).elim default (fun z => z.1.2.2) = _
    simp only [List.getElem?_eq_getElem hj,Option.elim_some,List.getElem_reverse,
      List.getElem_drop,List.length_drop,
      show d+(y.length-d-1-j.val) = y.length-1-j.val by unfold d;omega,read]
    simp only [paint,List.getElem_ofFn,
      show (w.length:ℤ)-1-↑(y.length-1-j.val) = (j.val:ℤ) by omega,tone,
      dite_eq_left (by omega : 0 ≤ (j.val:ℤ) ∧ (j.val:ℤ) < ↑(2*m : ℕ)),Int.toNat_natCast]

theorem anchors : ∃ (m : ℕ) (a b : Ink α m), 0 < m ∧ Anchors T a b :=
  anchors_above T 0 0

end CellularAutomata.UniformLocal.UnitRate
