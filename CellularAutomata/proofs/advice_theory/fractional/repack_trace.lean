import CellularAutomata.proofs.advice_theory.local_horizon.cart

namespace CellularAutomata.Fractional.TracePackets

open CellAutomaton LocalHorizon MarkedPrefix.LT

variable {α Γ : Type} [Alphabet α] [Alphabet Γ]

/-- Spread a triple over three successive ticks. The outer option denotes
an event; an event carrying `none` is genuine right-border data. -/
private abbrev history3 (T : CArtTransducer α Γ) : TraceKx where
  k := 2
  α := Option α
  β := Option (Fin 3 → Option Γ)
  C_orig := (cartProducer T).source

private def emitLane (h : Fin 3 → Option (Option (Fin 3 → Option Γ))) :
    Option (Option Γ) :=
  ((h 2).join.map (· 0)).or (((h 1).join.map (· 1)).or ((h 0).join.map (· 2)))

private def dispatch (T : CArtTransducer α Γ) :=
  (history3 T).C.map_project emitLane

private theorem dispatch_at (T : CArtTransducer α Γ) (w : Word α) (hw : w ≠ [])
    (p u : ℕ) :
    (dispatch T).comp w (3+2*p+u) p =
      if u < 3 then some (word_to_config (T.advice w) ((3*p+u : ℕ) : ℤ)) else none := by
  let base := 1+2*p+u
  have hhist := (history3 T).spec_at (word_to_config w) base (p : ℤ)
  have htime : 3+2*p+u = base+(history3 T).k := by dsimp [base]; omega
  rw [dispatch, comp_of_map_project, htime, hhist]
  have packet (s : ℕ) : (cartProducer T).source.comp w s (p : ℤ) =
      if s = 3+2*p then
        some (SpeedupKx.compress 3 (word_to_config (T.advice w)) p) else none :=
    (cartProducer T).emits w trivial hw _ _
  simp only [emitLane, history3, packet, base, Fin.val_zero, Fin.val_one,
    show (2 : Fin 3).val = 2 from rfl, Nat.add_zero, Option.join_some]
  by_cases hu : u < 3
  · interval_cases u <;> simp +arith [SpeedupKx.compress, Option.or]
  · simp [hu, show 1+2*p+u+2 ≠ 3+2*p by omega,
      show 1+2*p+u+1 ≠ 3+2*p by omega, show 1+2*p+u ≠ 3+2*p by omega]

/-- Local insertions take priority; in their absence forward the right
neighbor's previous output. Thus the serialized trace streams left. -/
private def wire {ι γ : Type} [Alphabet γ] (S : CellAutomaton ι (Option γ)) :
    CellAutomaton ι γ where
  Q := S.Q × γ
  embed a := (S.embed a, default)
  δ l c r := (S.δ l.1 c.1 r.1, (S.project r.1).getD r.2)
  project c := (S.project c.1).getD c.2

private theorem wire_controller {ι γ : Type} [Alphabet γ] (S : CellAutomaton ι (Option γ))
    (v : Config ι) (t : ℕ) (p : ℤ) :
    ((wire S).nextt ⦋v⦌ t p).1 = S.nextt ⦋v⦌ t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [nextt_succ, nextt_succ, next_apply, next_apply]
    change S.δ _ _ _ = S.δ _ _ _
    rw [ih,ih,ih]

private theorem wire_step {ι γ : Type} [Alphabet γ] (S : CellAutomaton ι (Option γ))
    (v : Config ι) (t : ℕ) (p : ℤ) :
    (wire S).comp ⦋v⦌ (t+1) p =
      (S.comp ⦋v⦌ (t+1) p).getD ((wire S).comp ⦋v⦌ t (p+1)) := by
  change (S.project (((wire S).nextt ⦋v⦌ (t+1) p).1)).getD _ = _
  rw [wire_controller]
  rw [nextt_succ (wire S), next_apply]
  rfl

private theorem stream_at (T : CArtTransducer α Γ) (w : Word α) (hw : w ≠ [])
    (t p : ℕ) (ht : 3+2*p ≤ t) :
    (wire (dispatch T)).comp w t p =
      word_to_config (T.advice w) ((t+p-3 : ℕ) : ℤ) := by
  induction t generalizing p with
  | zero => omega
  | succ t ih =>
    rw [wire_step]
    let u := t+1-(3+2*p)
    have htime : 3+2*p+u = t+1 := by dsimp [u]; omega
    rw [← htime, dispatch_at T w hw p u]
    by_cases h : u < 3
    · rw [if_pos h, Option.getD_some]
      congr 2
      omega
    · rw [if_neg h, Option.getD_none]
      rw [← Nat.cast_one, ← Nat.cast_add, ih (p+1) (by omega)]
      congr 2
      omega

private abbrev history (q : ℕ) [NeZero q] (T : CArtTransducer α Γ) : TraceKx where
  k := q
  α := Option α
  β := Option Γ
  C_orig := wire (dispatch T)

/-- Sample the first `q` lanes of the stream history on the `q`-ray. A fixed
three-tick offset accounts for the original triple producer's startup. -/
def source (q : ℕ) [NeZero q] (hq : 3 ≤ q) (T : CArtTransducer α Γ) :
    CellAutomaton (Option α) (Option (Fin q → Option Γ)) :=
  ((history q T).C ⨂ Normalize.raw q (q+3) (by omega) α).map_project
    (fun (values,pulse) => pulse.map fun _ => RawPack.readPacket values)

theorem source_spec (q : ℕ) [NeZero q] (hq : 3 ≤ q) (T : CArtTransducer α Γ)
    (w : Word α) (hw : w ≠ []) (t p : ℕ) :
    (source q hq T).comp w t p =
      if t = q+3+(q-1)*p then some (SpeedupKx.compress q (word_to_config (T.advice w)) p)
      else none := by
  rw [source, comp_of_map_project, ca_zip_comp,
    Normalize.raw_spec (q+3) (by omega) (by omega) w hw]
  by_cases ht : t = q+3+(q-1)*p
  · simp only [if_pos ht, Option.map_some, Option.some.injEq]
    let base := 3+(q-1)*p
    rw [show t = base+(history q T).k by dsimp [base]; omega,
      (history q T).spec_at (word_to_config w) base p]
    funext j
    change (wire (dispatch T)).comp w (base+j.val) p = _
    have hbase : 3+2*p ≤ base+j.val := by
      have h := Nat.mul_le_mul_right p (show 2 ≤ q-1 by omega)
      dsimp [base]
      omega
    rw [stream_at T w hw _ p hbase]
    have hmul : (q-1)*p+p = q*p := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    change word_to_config _ ((base + j.val + p - 3 : ℕ) : ℤ) =
      word_to_config _ ((p : ℤ)*q + j)
    rw [show base+j.val+p-3 = q*p+j.val by dsimp [base]; omega]
    push_cast
    rw [mul_comm (q : ℤ) p]
  · simp [ht]

end CellularAutomata.Fractional.TracePackets
