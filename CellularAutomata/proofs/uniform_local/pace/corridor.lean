import CellularAutomata.proofs.uniform_local.pace.edges

/-!
# Bounded cumulative delay forces a readable strip

Stop the right path just before it would go below half height. This
register contains the full word, with at most `D` spare levels. At time
`m` the right and left extremes still contain the two label blocks up
to bounded losses. So the register lies near `(n/2,n/2)`, and every
left predecessor stays close to the outgoing diagonal.
-/

namespace CellularAutomata.UniformLocal.Pace

open UnitRate (Input Target Ink paint Anchors length_paint bounds)
open Motion (move)

variable {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ]

def Inside (T : Table (Option α) (Option β)) (w : Word α) (K : ℕ) :
    ℕ → ℤ → T.Slot → Prop
  | 0,p,_ => -(K:ℤ) ≤ p ∧ p ≤ K
  | t+1,p,i => -(K:ℤ) ≤ p-↑(t+1 : ℕ) ∧ p-↑(t+1 : ℕ) ≤ K ∧
    2*(t+1) ≤ (contents T w (t+1) p i).length + K ∧
    ((instruction T i (T.logCA.comp w (t+1) p)).1 = none → 2*(t+1) ≤ K) ∧
    ∀ j, (instruction T i (T.logCA.comp w (t+1) p)).1 = some j →
      Inside T w K t (p+move j.1) j.2

theorem Inside.ready {T : Table (Option α) (Option β)} {w : Word α} {K t : ℕ}
    {p : ℤ} {i : T.Slot} (h : Inside T w K t p i) :
    2*t ≤ (contents T w t p i).length + K := by
  cases t with
  | zero => omega
  | succ t => rw [Inside] at h;exact h.2.2.1

private theorem short {T : Table (Option α) (Option β)} {w : Word α} {K t : ℕ}
    {p : ℤ} {i : T.Slot} (lo : (t:ℤ) ≤ p+K) (hi : p+t ≤ (K:ℤ))
    (early : 2*t ≤ K) : Inside T w K t p i := by
  induction t generalizing p i with
  | zero => rw [Inside];omega
  | succ t ih =>
    rw [Inside]
    refine ⟨by omega,by omega,by omega,by omega,fun j _ => ?_⟩
    have := bounds j.1
    exact ih (by omega) (by omega) (by omega)

private theorem seek {T : Table (Option α) (Option β)} {w : Word α} {D t h : ℕ}
    {p : ℤ} {i : T.Slot} {v : Word β}
    (b : Bounds T D) (top : Holds T w t p i h v) (H : ℕ) (le : H ≤ h) :
    ∃ s q j e, Holds T w s q j e v ∧ H ≤ e ∧ e ≤ H+D := by
  induction t generalizing p i h with
  | zero =>
    have := initial b top
    exact ⟨_,_,_,_,top,le,by omega⟩
  | succ t ih =>
    by_cases near : h ≤ H+D
    · exact ⟨_,_,_,_,top,le,near⟩
    obtain ⟨j,d,cost,prev,_⟩ := descend b top (by omega) false
    exact ih prev (by omega)

variable (U : Table (Option (Input α)) (Option (Target α Γ)))

structure Window where
  D : ℕ
  B : ℕ
  m : ℕ
  a : Ink α m
  b : Ink α m
  cost : Bounds U D
  lag : ∀ {w t p i h v}, B ≤ h → h ≤ List.length v → Holds U w t p i h v → t ≤ h+B
  room : 4*(B+D+1) < m
  fixed : Anchors U a b (B+D)

omit [Alphabet Γ] in
theorem window (lag : U.BoundedLag) : Nonempty (Window U) := by
  obtain ⟨D,cost⟩ := bounded U
  obtain ⟨B,pace⟩ := lag
  obtain ⟨m,a,b,room,fixed⟩ := UnitRate.anchors_above U (B+D) (4*(B+D+1))
  exact ⟨⟨D,B,m,a,b,cost,pace,room,fixed⟩⟩

namespace Window

variable {U} (W : Window U) {w : Word α} {t h : ℕ} {p : ℤ} {i : U.Slot} {v : Word (Target α Γ)}

private theorem right (first : v.map Prod.fst = paint W.a W.b w)
    (long : 2*W.m ≤ v.length) (hit : Holds U (paint W.a W.b w) t p i h v)
    (tall : W.B ≤ h) (fits : h ≤ v.length) (time : W.m ≤ t) :
    (w.length:ℤ) ≤ p+t+2*W.m := by
  induction t, time using Nat.le_induction generalizing p i h with
  | base =>
    have pace := W.lag tall fits hit
    have := W.fixed.right first (by omega) (by omega) (i := i) hit
    omega
  | succ t _ ih =>
    have pace := W.lag tall fits hit
    have := W.room
    obtain ⟨j,d,cost,prev,_⟩ := descend W.cost hit (by omega) false
    have line := ih prev (by omega) (by omega)
    have := bounds j.1
    omega

private structure Slice (w : Word α) (t : ℕ) (p : ℤ) (i : U.Slot) (h : ℕ)
    (v : Word (Target α Γ)) : Prop where
  hit : Holds U (paint W.a W.b w) t p i h v
  pre : v.map Prod.fst <+: paint W.a W.b w
  tall : W.B+2*W.D ≤ h
  wide : 2*h ≤ v.length+2*W.D
  fits : v.length ≤ 2*h+1

variable {W}

omit [Alphabet α] [Alphabet Γ] in
private theorem Slice.pace (s : W.Slice w t p i h v) : t ≤ h+W.B := by
  have := s.tall
  have := s.wide
  exact W.lag (by omega) (by omega) s.hit

private theorem Slice.step (s : W.Slice w (t+1) p i h v) (time : W.m ≤ t) :
    ∃ (j : Fin 3 × U.Slot) (e : ℕ) (u : Word (Target α Γ)), W.Slice w t (p+move j.1) j.2 e u ∧
      u <+: v ∧ v.length ≤ u.length+2*W.D ∧
      (instruction U i (U.logCA.comp (paint W.a W.b w) (t+1) p)).1 = some j := by
  have := s.pace
  have := W.room
  obtain ⟨j,d,cost,prev,ref⟩ := descend W.cost s.hit (by omega) true
  let u := v.take (v.length-2*d)
  have len : u.length = v.length-2*d := by simp [u]
  have sub : u <+: v := List.take_prefix _ _
  have := s.wide
  have := s.fits
  exact ⟨j,h-d,u,⟨prev,(sub.map _).trans s.pre,by omega,by omega,by omega⟩,
    sub,by omega,ref rfl⟩

private theorem Slice.upper (s : W.Slice w t p i h v) (time : W.m ≤ t) :
    p ≤ t+2*(W.m:ℤ) := by
  induction t, time using Nat.le_induction generalizing p i h v with
  | base =>
    have := s.pace
    have := s.wide
    have := W.fixed.left s.pre (by omega) s.fits (i := i) s.hit
    omega
  | succ t ht ih =>
    obtain ⟨j,_,_,prev,_⟩ := s.step ht
    have := ih prev
    have := bounds j.1
    omega

private theorem Slice.inside (s : W.Slice w t p i h v) (time : W.m ≤ t)
    (lo : (t:ℤ) ≤ p+4*W.m) : Inside U (paint W.a W.b w) (4*W.m) t p i := by
  have hi := s.upper time
  induction t, time using Nat.le_induction generalizing p i h v with
  | base => exact short (by omega) (by omega) (by omega)
  | succ t ht ih =>
    rw [Inside]
    obtain ⟨j,_,_,prev,_,_,ref⟩ := s.step ht
    refine ⟨by omega,by omega,?_,by simp [ref],?_⟩
    · rw [contents,s.hit,tip_payload _ _ s.fits]
      have := s.pace
      have := s.wide
      have := W.room
      omega
    intro k eq
    have same := Option.some.inj (eq.symm.trans ref)
    subst k
    have := bounds j.1
    exact ih prev (by omega) (prev.upper ht)

private theorem Slice.earlier (s : W.Slice w t p i h v) (lo : (t:ℤ) ≤ p+4*W.m)
    (r : ℕ) (time : W.m ≤ r) (le : r ≤ t) :
    ∃ q j e u, W.Slice w r q j e u ∧ (r:ℤ) ≤ q+4*W.m ∧ u <+: v ∧
      v.length ≤ u.length+2*W.D*(t-r) := by
  induction t, le using Nat.le_induction generalizing p i h v with
  | base => exact ⟨_,_,_,_,s,lo,List.prefix_rfl,Nat.le_add_right ..⟩
  | succ t ht ih =>
    obtain ⟨j,_,_,prev,sub,bound,_⟩ := s.step (time.trans ht)
    have := bounds j.1
    obtain ⟨q,k,e,u,hit,lower,pre,size⟩ := ih prev (by omega)
    refine ⟨q,k,e,u,hit,lower,pre.trans sub,?_⟩
    rw [Nat.succ_sub ht,Nat.mul_succ]
    omega

variable (W)

def cutoff := 2*(W.D*(W.m+1)+4*W.m+1)
def tail := W.cutoff + 2*W.D*(W.D+W.B+2*W.m+1)

theorem recover {A : Advice α Γ}
    (cover : U.Covers (A.lift (Prod.fst : Input α → α)).retainInput)
    (long : W.cutoff ≤ w.length) :
    let r := w.length/2-(2*W.m+1)
    ∃ p i z, Inside U (paint W.a W.b w) (4*W.m) r p i ∧ List.length z ≤ W.tail ∧
      (contents U (paint W.a W.b w) r p i).map Prod.snd ++ z = A w := by
  intro r
  unfold cutoff at long
  have room := W.room
  let x := paint W.a W.b w
  let y := (A.lift (Prod.fst : Input α → α)).retainInput x
  have len : y.length = w.length := by simp [y,x]
  have first : y.map Prod.fst = x := Advice.retainInput_fst _ _
  have second : y.map Prod.snd = A w := by
    unfold y
    rw [Advice.retainInput_snd]
    simp [x,Advice.lift]
  have ne : x ≠ [] := List.ne_nil_of_length_pos (by rw [length_paint];omega)
  obtain ⟨t,p,_,i,top⟩ := cover x ne
  change Holds U x t p i (y.length-1) y at top
  obtain ⟨s,q,j,h,hit,low,high⟩ := seek W.cost top (w.length/2) (by omega)
  have time : W.m ≤ s := by
    have early := height W.cost hit
    by_contra! lt
    have := Nat.mul_le_mul_left W.D (show s+1 ≤ W.m+1 by omega)
    omega
  have line := W.right first (by omega) hit (by omega) (by omega) time
  have mid : W.Slice w s q j h y :=
    ⟨hit,first ▸ List.prefix_rfl,by omega,by omega,by omega⟩
  have := mid.pace
  have := mid.upper time
  obtain ⟨q',j',e,u,early,lower,pre,size⟩ := mid.earlier (by omega) r
    (by unfold r;omega) (by unfold r;omega)
  obtain ⟨suffix,eq⟩ := pre
  refine ⟨q',j',suffix.map Prod.snd,early.inside (by unfold r;omega) lower,?_,?_⟩
  · have part := congrArg List.length eq
    rw [List.length_append] at part
    have := Nat.mul_le_mul_left (2*W.D) (show s-r ≤ W.D+W.B+2*W.m+1 by unfold r;omega)
    rw [List.length_map,tail]
    omega
  · rw [contents,early.hit,tip_payload _ _ early.fits,← List.map_append,eq,second]

end Window

end CellularAutomata.UniformLocal.Pace
