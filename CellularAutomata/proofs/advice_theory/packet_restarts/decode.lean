import CellularAutomata.proofs.advice_theory.packet_restarts.boundaries
import CellularAutomata.proofs.advice_theory.packet_restarts.coverage

/-!
# Decoding arbitrary locally clocked packets with field restarts

Run three independent colors, plus the fixed-delay diagonal for short
gaps. Every nonempty answer must be correct, even from a field chosen
for another packet. Coverage only has to guarantee one nonempty answer.
-/

namespace CellularAutomata.PacketRestarts

open CellAutomaton LocalHorizon Fractional

theorem Ready.budget {α Γ : Type} {Q κ D : ℕ} {C : Source α Γ Q}
    {w : Word α} {y : Word Γ} (r : Ready D κ C w y) (hq : 16 ≤ Q)
    (hκ : Q ≤ κ) (width : Q = 8*D) :
    (Signals.schedule hq hκ r).Budget w.length := by
  intro p hp
  have h := Nat.mul_le_mul_left 8 (r.bound p hp)
  change Q*(r.time p+p)+8*w.length ≤ Q*(w.length+κ)+8*(Q*p)
  simpa only [Nat.mul_add 8 (D * _),← Nat.mul_assoc 8 D,← width] using h

namespace Decode

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {D Q κ : ℕ} [NeZero Q]
  (hq : 16 ≤ Q) (hκ : Q ≤ κ) (C : Source α Γ Q)
  {w : Word α} {y : Word Γ}

private def fits (Q κ a p m t : ℕ) :=
  let cut := (Schedule.band Q).selector.lengths m
  Replay.start Q+Q*(p-a) < cut ∧ Replay.start Q+t+p < κ+Q*a+cut

private noncomputable def job (hq : 16 ≤ Q) (C : Source α Γ Q) :=
  RTCut.fromCut (Schedule.band Q) (Replay.ca hq C)

omit [Alphabet α] [Alphabet Γ] in
private theorem slot (i : ℕ) (hi : i < y.length) :
    SpeedupKx.compress Q (word_to_config y) (↑(i/Q) : ℤ)
      ⟨i%Q,Nat.mod_lt _ (NeZero.pos _)⟩ = some y[i] := by
  change word_to_config y ((↑(i/Q):ℤ)*Q+↑(i%Q)) = _
  rw [show (↑(i/Q):ℤ)*Q+↑(i%Q) = i by exact_mod_cast Nat.div_add_mod' i Q,
    word_to_config_natcast_eq hi]

open Classical in
omit [Alphabet α] in
private theorem inside (r : Ready D κ C w y) {a : ℕ} {v : Word (Replay.Letter C)}
    (input : Replay.Boundary C w a κ v) (j : ℕ) (hj : j < v.length)
    (hy : Q*a+j < y.length) (hk : Q ≤ κ) :
    ((job hq C) v)[j]'(by simpa using hj) =
      if fits Q κ a (a+j/Q) v.length (r.time (a+j/Q)) then some y[Q*a+j] else none := by
  let k := (Schedule.band Q).selector.lengths v.length
  let p := j/Q
  let t := k-1-p
  have slope (u : ℕ) : (Q-1)*u+u = Q*u := by
    rw [← Nat.succ_mul,show (Q-1).succ = Q by omega]
  have ha := slope a
  have hp := slope p
  have val := slot (Q := Q) _ hy
  simp only [Nat.mul_add_div (NeZero.pos Q),Nat.mul_add_mod] at val
  rw [job,RTCut.fromCut_at _ _ _ _ hj]
  change (if p < k then ((Replay.ca hq C).comp v t p).bind
    (· ⟨j%Q,Nat.mod_lt _ (NeZero.pos _)⟩) else none) = _
  have limit := (Schedule.band Q).selector.lengths.bound v.length
  change k ≤ v.length at limit
  simp only [fits,Nat.add_sub_cancel_left]
  split
  next h =>
    have eq : t+p+1 = k := by unfold t;omega
    rw [Replay.sample C hq input hk t p (by omega),r.held]
    change _ = if Replay.start Q+Q*p < k ∧
      Replay.start Q+r.time (a+p)+(a+p) < κ+Q*a+k then _ else _
    split_ifs <;> first | omega | rfl | exact val
  next h =>
    have no : ¬ Replay.start Q+Q*(j/Q) <
        (Schedule.band Q).selector.lengths v.length := by
      change ¬ Replay.start Q+Q*p < k
      omega
    simp only [no,false_and,ite_false]

private noncomputable def track (hq : 16 ≤ Q) (hκ : Q ≤ κ) (C : Source α Γ Q) (c : Fin 3) :=
  (Prepare.tags hq hκ C c).compose (Fields.each (job hq C))

private def Fast (S : Schedule) (p : ℕ) :=
  S.time p ≤ S.clock p+Schedule.delay S.Q (Replay.start S.Q)

private def Hit (S : Schedule) (n p : ℕ) (c : Fin 3) :=
  ∃ a d, a ≤ p ∧ p < d ∧ S.Flag c a ∧
    (∀ i, a < i → i < d → ¬ S.Flag c i) ∧
    ∀ l ≥ min (n-S.Q*a) (S.Q*(d-a)), fits S.Q S.κ a p l (S.time p)

private def Answer (b : Option Γ) (x : Γ) (needed : Prop) : Prop :=
  (b = none ∨ b = some x) ∧ (needed → b = some x)

omit [Alphabet Γ] in
private theorem Answer.or {b b' : Option Γ} {x : Γ} {u u' : Prop}
    (s : Answer b x u) (s' : Answer b' x u') : Answer (b.or b') x (u ∨ u') := by
  rcases s.1 with rfl|rfl
  · exact ⟨s'.1,fun h => s'.2 (h.resolve_left (by simpa using s.2))⟩
  · exact ⟨Or.inr rfl,fun _ => rfl⟩

private theorem field (c : Fin 3) (r : Ready D κ C w y)
    (i : ℕ) (hi : i < w.length) (hy : i < y.length) :
    Answer ((track hq hκ C c w)[i]'(by simpa using hi)) y[i]
      (Hit (Signals.schedule hq hκ r) w.length (i/Q) c) := by
  classical
  obtain ⟨a,v,lo,up,first,clear,last,data,cell⟩ :=
    Prepare.locate hq hκ C c (job hq C) i hi r
  let j := i-Q*a
  have eq : Q*a+j = i := Nat.add_sub_of_le lo
  have hj : j < v.length := by omega
  have at_j := inside hq C r data j hj (by omega) hκ
  have packet : a+j/Q = i/Q := by rw [← eq,Nat.mul_add_div (NeZero.pos Q)]
  simp only [packet,eq] at at_j
  rw [List.getElem?_eq_getElem (by simpa using hi),
    List.getElem?_eq_getElem (by rw [advice_len];exact hj),at_j] at cell
  change Answer ((Fields.each (job hq C) (Prepare.tags hq hκ C c w))[i]'_) _ _
  rw [Option.some.inj cell]
  refine ⟨by split <;> simp,?_⟩
  rintro ⟨b,d,bp,pd,marked,empty,room⟩
  have ap : a ≤ i/Q := Nat.le.intro packet
  have le : Q*(i/Q) ≤ i := Nat.mul_div_le i Q
  have same : a = b := by
    rcases lt_trichotomy a b with lt|same|gt
    · exact (clear b lt ((Nat.mul_le_mul_left _ bp).trans_lt (le.trans_lt up)) marked).elim
    · exact same
    exact (empty a gt (ap.trans_lt pd) first).elim
  subst b
  apply ite_eq_left
  apply room
  change min (w.length-Q*a) (Q*(d-a)) ≤ v.length
  rcases last with e|⟨b,e,mark⟩
  · exact (min_le_left ..).trans (by omega)
  have db : d ≤ b := by
    by_contra! h
    have ab := Nat.lt_of_mul_lt_mul_left (show Q*a < Q*b by omega)
    exact empty b ab h mark
  apply (min_le_right ..).trans
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left Q db
  omega

private def fast (hq : 16 ≤ Q) (hκ : Q ≤ κ) (C : Source α Γ Q) :=
  readout Q (RTCut.ray Q (κ+Schedule.delay Q (Replay.start Q))
    (le_trans (by decide : 2 ≤ 16) hq) (hκ.trans (Nat.le_add_right ..)) α)
    (C.map_project (·.getD (fun _ => none)))

private theorem quick (r : Ready D κ C w y) (i : ℕ) (hi : i < w.length) (hy : i < y.length) :
    Answer ((fast hq hκ C w)[i]'(by simpa using hi)) y[i]
      (Fast (Signals.schedule hq hκ r) (i/Q)) := by
  simp only [fast,readout_getElem _ _ _ _ _ hi,comp_of_map_project,RTCut.ray,r.held,
    Fast,Schedule.clock,Signals.schedule]
  split
  · exact ⟨Or.inr (slot i hy),fun _ => slot i hy⟩
  · exact ⟨Or.inl rfl,by intro;omega⟩

private def select (v : ((Option Γ × Option Γ) × Option Γ) × Option Γ) :=
  (((v.1.1.1.or v.1.1.2).or v.1.2).or v.2).getD default

noncomputable def advice (hq : 16 ≤ Q) (hκ : Q ≤ κ) (C : Source α Γ Q) :=
  let T := track hq hκ C
  ((((fast hq hκ C).zip (T 0)).zip (T 1)).zip (T 2)).map select

set_option synthInstance.maxSize 256 in
theorem pipeline : CutPipeline true (advice hq hκ C) := by
  have f : CutPipeline true (fast hq hκ C) :=
    .two (RTCut.on_ray (by omega) (by omega) _).some
  have t (c) : CutPipeline true (track hq hκ C c) :=
    (Prepare.pipeline hq hκ C c).comp
      (RTCut.fromCut_pipeline (fields := true) _ _).each
  exact (((f.zip (t 0)).zip (t 1)).zip (t 2)).map _

theorem spec (r : Ready D κ C w y) (width : Q = 8*D) (len : y.length = w.length) :
    advice hq hκ C w = y := by
  let S := Signals.schedule hq hκ r
  have budget : S.Budget w.length := r.budget hq hκ width
  apply List.ext_getElem (by simp [len])
  intro i _ hy
  have hi : i < w.length := by omega
  let p := i/Q
  have f := quick hq hκ C r i hi hy
  have t (c : Fin 3) := field hq hκ C c r i hi hy
  have answer := ((f.or (t 0)).or (t 1)).or (t 2)
  have someValue := answer.2 (by
    rcases Schedule.cover budget (Replay.start Q) p ((Nat.mul_div_le i Q).trans_lt hi) with
      early|⟨a,d,lo,up,active,clear,room⟩
    · exact .inl (.inl (.inl early))
    have hit : Hit S w.length p (S.pulse a).color :=
      ⟨a,d,lo,up,.inr ⟨active,rfl⟩,clear,room⟩
    generalize (S.pulse a).color = c at hit
    fin_cases c
    · exact .inl (.inl (.inr hit))
    · exact .inl (.inr hit)
    · exact .inr hit)
  simp only [advice,Advice.map_apply,Advice.zip_apply,List.getElem_map,List.getElem_zip,select]
  rw [someValue]; rfl

end Decode
end CellularAutomata.PacketRestarts

namespace CellularAutomata

open Fractional LocalHorizon PacketRestarts

variable {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ]
  {A : Advice α Γ} {valid : Word α → Prop}

/-- An arbitrary promised-domain packet layer has a total restartable
extension. No test of the promise is needed, nor any agreement off it. -/
theorem Advice.IsPacketReadoutOn.restartable_extension (h : A.IsPacketReadoutOn valid) :
    ∃ B : Advice α Γ, WithRestarts B ∧ ∀ w, valid w → B w = A w := by
  obtain ⟨m,c,spec⟩ := h
  let P := Normalize.producer c.startup c.horizon m.data c.admissible
  let C := Regroup.source P.source
  have hq : 16 ≤ 8*m.width := by have := m.width_ge_two;omega
  have hk : 8*m.width ≤ c.startup+8*m.width+16 := by omega
  refine ⟨(Decode.advice hq hk C).map Prod.snd,
    (restartable_iff_rtCuts.mpr (Decode.pipeline hq hk C)).map _,?_⟩
  intro w hw
  by_cases ne : w = []
  · apply List.ext_getElem (by simp)
    simp [ne]
  have r := Regroup.ready P w hw ne (by
    intro p hp
    change Normalize.release (q := m.width) c.startup c.horizon w p = _
    rw [Normalize.release,ite_eq_right (by omega)])
  rw [Advice.map_apply,Decode.spec hq hk C r rfl (advice_len ..),← spec w hw]
  exact retainInput_snd c.readout w

theorem Fractional.WithRestarts.compOn {B : Advice Γ β}
    (h : WithRestarts A) (read : B.IsPacketReadoutOn (· ∈ Set.range A)) :
    WithRestarts (A.compose B) := by
  obtain ⟨E,program,agrees⟩ := read.restartable_extension
  have eq : A.compose E = A.compose B :=
    advice_eq_iff (funext fun w => agrees _ ⟨w,rfl⟩)
  exact eq ▸ h.comp program

theorem Advice.HasPacketStages.restartable {k : ℕ} (h : HasPacketStages k A) :
    WithRestarts A := by
  induction h with
  | twoStage t => exact .twoStage t
  | packet _ m c after ih =>
    exact (ih.compOn ⟨m,c,fun _ _ => rfl⟩).comp (.twoStage ⟨after,rfl⟩)

end CellularAutomata
