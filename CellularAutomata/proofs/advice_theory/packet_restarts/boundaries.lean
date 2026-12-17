import CellularAutomata.proofs.advice_theory.packet_restarts.replay
import CellularAutomata.proofs.advice_theory.packet_restarts.signals
import CellularAutomata.proofs.advice_theory.fractional.rt_cut

/-!
# Supplying both replay boundaries by two-stage advice

The packet diagonal gives the history and the start flags. For the
vertical trace, a priority shift takes the rightmost active transmitter
on each incoming diagonal. This restarts the trace exactly at the new
field, including when the last packet is only partially occupied.
-/

namespace CellularAutomata.PacketRestarts

open CellAutomaton LocalHorizon Fractional

variable {α β Γ : Type} [Alphabet β]

namespace Relay

variable (E : CArtTransducer α (Option β))

private def send (s : E.Q × Option β) := s.2.or (E.project s.1)

def ca : CArtTransducer α (Option β) where
  Q := E.Q × Option β
  embed x := (E.embed x,none)
  δ l m r := (E.δ l.1 m.1 r.1,send E r)
  project := send E

private theorem source (w : Word α) (t : ℕ) (p : ℤ) :
    ((ca E).nextt w t p).1 = E.nextt w t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    change E.δ _ _ _ = _
    rw [ih,ih,ih]

private theorem step (w : Word α) (t p : ℕ) :
    (ca E).comp w (t+1) p =
      ((ca E).comp w t (↑(p+1 : ℕ))).or (E.comp w (t+1) p) := by
  rw [comp_apply]
  change (((ca E).nextt w (t+1) p).2).or (E.project _) = _
  rw [source,nextt_succ,next_apply,show (↑(p+1 : ℕ) : ℤ) = (p:ℤ)+1 by omega]
  rfl

private theorem silent (w : Word α) (t p : ℕ)
    (quiet : ∀ j, p ≤ j → j ≤ p+t → E.comp w (p+t-j) j = none) :
    (ca E).comp w t p = none := by
  induction t generalizing p with
  | zero =>
    change E.comp w 0 p = none
    simpa using quiet p le_rfl le_rfl
  | succ t ih =>
    rw [step,ih (p+1) (by
      rw [show p+1+t = p+(t+1) by omega]
      exact fun j lo hi => quiet j (by omega) hi)]
    simpa using quiet p le_rfl (by omega)

theorem arrives (w : Word α) (t a : ℕ) (ha : a ≤ t) (x : β)
    (here : E.comp w (t-a) a = some x)
    (quiet : ∀ j, a < j → j ≤ t → E.comp w (t-j) j = none) :
    (ca E).trace w t = some x := by
  suffices ∀ s p : ℕ, p ≤ a → p+s = t → (ca E).comp w s p = some x by
    exact this t 0 (Nat.zero_le _) (Nat.zero_add _)
  intro s
  induction s with
  | zero =>
    intro p lo eq
    have hp : p = a := by omega
    subst p
    rw [show t-a = 0 by omega] at here
    exact here
  | succ s ih =>
    intro p lo eq
    rw [step]
    rcases eq_or_lt_of_le lo with rfl|lt
    · rw [silent E w s (p+1) (by rw [show p+1+s = t by omega];exact quiet)]
      rwa [show t-p = s+1 by omega] at here
    · rw [ih (p+1) lt (by omega)];rfl

end Relay

namespace Prepare

variable [Alphabet α]

private def delayed (κ : ℕ) (C : CArtTransducer α β) : Advice α β :=
  ⟨fun w => List.ofFn fun i : Fin w.length => C.trace w (κ+i.val), fun _ => List.length_ofFn⟩

private theorem delayed_two (κ : ℕ) (C : CArtTransducer α β) :
    Nonempty (delayed κ C).IsTwoStageAdvice := by
  have trace : (delayed κ C).DelayedTrace (3*κ) := by
    refine ⟨(idCA (Option α)).composeKSteps C (2*κ),?_⟩
    intro w i hi
    rw [composeKSteps_trace,idCA.comp_spec,ite_eq_left (by omega),
      show 3*κ+i-2*κ = κ+i by omega]
    simp only [delayed,List.getElem_ofFn]
    rfl
  obtain ⟨b,h⟩ := Advice.isGlobalPacketReadout_iff_boundedAnticipation_and_weak_rt_closed.mp
    trace.isGlobalPacketReadout
  exact b.weak_iff_twoStage.mp h

variable {Q κ : ℕ} [NeZero Q]

private def head (hq : 16 ≤ Q) (hκ : Q ≤ κ) (C : Source α Γ Q) (c : Fin 3) :=
  readout Q (RTCut.ray Q κ (by omega) hκ α)
    ((history Q C ⨂ Signals.ca Q κ hq C c).map_project fun (s,v) (i : Fin Q) =>
      (s,decide (i.val = 0) && v.isSome))

def tags (hq : 16 ≤ Q) (hκ : Q ≤ κ) (C : Source α Γ Q) (c : Fin 3) :
    Advice α (Replay.Letter C × Bool) :=
  ((head hq hκ C c).zip (delayed κ (Relay.ca (Signals.ca Q κ hq C c)))).map
    fun ((s,b),v) => ((s,v.getD default),b)

set_option synthInstance.maxSize 256 in
theorem pipeline (hq : 16 ≤ Q) (hκ : Q ≤ κ) (C : Source α Γ Q) (c : Fin 3) :
    CutPipeline true (tags hq hκ C c) :=
  ((CutPipeline.two (fields := true) (RTCut.on_ray (by omega) hκ _).some).zip
    (.two (delayed_two κ _).some)).map _

variable {D : ℕ} {w : Word α} {y : Word Γ}
  (hq : 16 ≤ Q) (hκ : Q ≤ κ) (C : Source α Γ Q) (c : Fin 3)
  (h : Ready D κ C w y)

theorem flag (i : ℕ) (hi : i < w.length) :
    ((tags hq hκ C c w)[i]'(by simpa using hi)).2 = true ↔
      i%Q = 0 ∧ (Signals.schedule hq hκ h).Flag c (i/Q) := by
  have ne := List.ne_nil_of_length_pos (by omega : 0 < w.length)
  simp only [tags,Advice.map_apply,Advice.zip_apply,List.getElem_map,List.getElem_zip,
    head,readout_getElem _ _ _ _ _ hi,comp_of_map_project,ca_zip_comp]
  let S := Signals.schedule hq hκ h
  change (decide (i%Q = 0) &&
    ((Signals.ca Q κ hq C c).comp w (S.clock (i/Q)) (↑(i/Q):ℤ)).isSome) = true ↔ _
  rw [Signals.spec hq C c hκ h ne]
  simp [S,apply_ite Option.isSome]

theorem diagonal (p : ℕ) (hp : Q*p < w.length) (j : Fin (Q+1)) :
    ((tags hq hκ C c w)[Q*p]'(by simpa using hp)).1.1 j =
      C.nextt w (κ+(Q-1)*p+j.val-Q) p := by
  simp only [tags,Advice.map_apply,Advice.zip_apply,List.getElem_map,List.getElem_zip,
    head,readout_getElem _ _ _ _ _ hp,comp_of_map_project,ca_zip_comp,history_at,
    Nat.mul_div_cancel_left _ (NeZero.pos Q)]
  rfl

theorem vertical (a i : ℕ) (hi : Q*a+i < w.length)
    (first : (Signals.schedule hq hκ h).Flag c a)
    (clear : ∀ p, a < p → Q*p ≤ Q*a+i → ¬ (Signals.schedule hq hκ h).Flag c p) :
    ((tags hq hκ C c w)[Q*a+i]'(by simpa using hi)).1.2 =
      C.nextt w (κ+(Q-1)*a+i) a := by
  let S := Signals.schedule hq hκ h
  let E := Signals.ca Q κ hq C c
  have ne := List.ne_nil_of_length_pos (by omega : 0 < w.length)
  have eq : S.clock a+a = κ+Q*a := S.cone a
  have at_a : E.comp w (κ+(Q*a+i)-a) a = some (C.nextt w (κ+(Q-1)*a+i) a) := by
    rw [show κ+(Q*a+i)-a = S.clock a+i by omega,Signals.spec hq C c hκ h ne,
      ite_eq_left ⟨Nat.le_add_right ..,first⟩]
    rfl
  have quiet (p : ℕ) (lo : a < p) (hp : p ≤ κ+(Q*a+i)) :
      E.comp w (κ+(Q*a+i)-p) p = none := by
    have cone : S.clock p+p = κ+Q*p := S.cone p
    rw [Signals.spec hq C c hκ h ne,ite_eq_right]
    rintro ⟨(le : S.clock p ≤ _),b⟩
    exact clear p lo (by omega) b
  have recv := Relay.arrives E w _ a (by omega) _ at_a quiet
  simp only [tags,Advice.map_apply,Advice.zip_apply,List.getElem_map,List.getElem_zip,
    delayed,List.getElem_ofFn]
  rw [recv]; rfl

theorem locate {β : Type} (F : Advice (Replay.Letter C) β) (i : ℕ) (hi : i < w.length)
    (r : Ready D κ C w y) :
    let S := Signals.schedule hq hκ r
    ∃ (a : ℕ) (v : Word (Replay.Letter C)),
      Q*a ≤ i ∧ i < Q*a+v.length ∧ S.Flag c a ∧
      (∀ p, a < p → Q*p < Q*a+v.length → ¬ S.Flag c p) ∧
      (Q*a+v.length = w.length ∨ ∃ b, Q*a+v.length = Q*b ∧ S.Flag c b) ∧
      Replay.Boundary C w a κ v ∧
      (Fields.each F (tags hq hκ C c w))[i]? = (F v)[i-Q*a]? := by
  let W := tags hq hκ C c w
  let S := Signals.schedule hq hκ r
  have len : W.length = w.length := advice_len ..
  have first : (W[0]'(by omega)).2 = true := by
    apply (flag hq hκ C c r 0 (by omega)).mpr
    exact ⟨Nat.zero_mod _,Or.inl (Nat.zero_div _)⟩
  obtain ⟨l,v,lo,hi',piece,out⟩ := Fields.each_at F W i (by omega) first
  have fit : l+v.length ≤ w.length := piece.fits.trans_eq len
  have head := piece.cell 0 (by omega)
  simp only [Nat.add_zero] at head
  have sent := (flag hq hκ C c r l (by omega)).mp (by rw [head];rfl)
  let a := l/Q
  have eq : Q*a = l := by
    have hp := Nat.div_add_mod l Q
    rw [sent.1,Nat.add_zero] at hp
    exact hp
  have clear (p : ℕ) (lt : a < p) (up : Q*p < Q*a+v.length) : ¬ S.Flag c p := by
    have lower := Nat.mul_lt_mul_of_pos_left lt (NeZero.pos Q)
    intro yes
    have marked := (flag hq hκ C c r (Q*p) (by omega)).mpr
      ⟨by simp,by rwa [Nat.mul_div_cancel_left _ (NeZero.pos Q)]⟩
    have at_p := piece.cell (Q*p-l) (by omega)
    simp only [Nat.add_sub_of_le (show l ≤ Q*p by omega)] at at_p
    rw [at_p] at marked
    simp at marked
    omega
  refine ⟨a,v,by omega,by omega,sent.2,clear,?_,⟨?_,?_⟩,by rw [eq];exact out⟩
  · by_cases last : l+v.length = w.length
    · exact .inl (by omega)
    obtain ⟨mod,active⟩ := (flag hq hκ C c r _ (by omega : l+v.length < w.length)).mp
      (piece.stop (by omega))
    have div := Nat.div_add_mod (l+v.length) Q
    exact .inr ⟨_,by rw [eq]; omega,active⟩
  · intro p hp j
    have diag := diagonal (w := w) hq hκ C c (a+p) (by rw [Nat.mul_add];omega) j
    simp only [show Q*(a+p) = l+Q*p by rw [Nat.mul_add,eq]] at diag
    rw [piece.cell _ hp] at diag
    exact diag
  · intro j hj
    have side := vertical hq hκ C c r a j (by omega) sent.2
      (fun p lt up => clear p lt (by omega))
    simp only [eq] at side
    rw [piece.cell j hj] at side
    exact side

end Prepare
end CellularAutomata.PacketRestarts
