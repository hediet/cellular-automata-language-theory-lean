import CellularAutomata.proofs.advice_theory.fractional.marker
import CellularAutomata.proofs.advice_theory.fractional.bent
import CellularAutomata.proofs.advice_theory.fractional.repack_trace
import CellularAutomata.proofs.advice_theory.marked_prefix.lt.rt_closed
import CellularAutomata.proofs.advice_theory.time_advice_combinators

namespace CellularAutomata.Fractional

open CellAutomaton MarkedPrefix LocalHorizon

noncomputable def Band.selector (f : Band) : Selector f where
  lengths := f.grid.selector
  inBand := ⟨f.grid.start, fun _ => f.grid_contains⟩
  marker := ⟨by
    let construction := f.grid.markerTwoStage Unit
    rw [← construction.spec]
    exact two_stage_is_rt_closed construction.witness⟩

variable {α Γ Δ : Type} [Alphabet α] [Alphabet Γ] [Alphabet Δ]

omit [Alphabet α] in
private theorem marked_at (l : BoundedSelector) (w : Word α) (hpos : 0 < l w.length) :
    (endpoint l α).annotate w = ReversalPackets.markedWord w (l w.length-1) := by
  apply List.ext_getElem (by simp [Advice.annotate])
  intro i hi _
  have hin : i < w.length := by simpa [Advice.annotate] using hi
  simp [Advice.annotate, ReversalPackets.markedWord, endpoint,
    show (i+1 = l w.length) ↔ (i = l w.length-1) by omega]

private theorem count_multiple {q M : ℕ} (hq : 0 < q) (hM : 0 < M) :
    packetCount q (q*M) = M := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [packetCount_of_pos _ _ (Nat.mul_pos hq (Nat.succ_pos _)), Nat.mul_succ,
    show q*m+q-1 = q*m+(q-1) by omega, Nat.mul_add_div hq,
    Nat.div_eq_of_lt (by omega : q-1 < q)]

omit [Alphabet α] [Alphabet Γ] in
private theorem forgetRaw (q : ℕ) (adv : Advice α Γ) (w : Word α) (p : ℕ) :
    (fun j => ((SpeedupKx.compress q (word_to_config (adv.annotate w)) p) j).map Prod.snd) =
      SpeedupKx.compress q (word_to_config (adv w)) p := by
  funext j
  by_cases hi : 0 ≤ (p:ℤ)*q+j ∧ (p:ℤ)*q+j < w.length <;>
    simp [SpeedupKx.compress, word_to_config, Advice.annotate, hi]

/-- An eventual exact packing is sufficient for the existing finite-strip
LT producer. In particular it need not be the half-length dyadic selector. -/
def prefixAtWidth {f : Band} (s : Selector f) {F : Advice α Γ} (hF : F.IsLtAdvice)
    (blank : Γ) (q : ℕ) (hq : 2 ≤ q)
    (hslack : (q-1+hF.c)*f.upper < (q-1)*f.den) (N : ℕ)
    (halign : ∀ n ≥ N, 0 < s.lengths n ∧ q ∣ s.lengths n) :
    Bent s (prefixTransform s.lengths F blank) := by
  letI : NeZero q := ⟨by omega⟩
  let controller := LT.PrefixPackets.prefixController q hq α
  let inner := LT.Producer.C q hF blank controller
  refine {
    q := q, κ := q, d := q-1+hF.c, cutoff := N, width := hq, startup := le_rfl,
    slack := hslack, source := inner.map_project (Option.map fun block j => (block j).map Prod.snd),
    packets := ?_ }
  intro w hn _
  obtain ⟨hpos,hdiv⟩ := halign w.length hn
  let M := s.lengths w.length / q
  have hlen : s.lengths w.length = q*M := (Nat.mul_div_cancel' hdiv).symm
  have hM : 0 < M := Nat.div_pos (Nat.le_of_dvd hpos hdiv) (by omega)
  obtain ⟨release,window,emits⟩ := LT.Producer.exists_packets q hF blank controller
    s.lengths w M hM hlen
  refine ⟨release, ?_, ?_⟩
  · intro p
    rw [hlen,count_multiple (by omega) hM]
    exact window p
  · intro t p
    rw [comp_of_map_project, marked_at _ _ hpos, hlen, emits]
    split
    · exact congrArg some (forgetRaw _ _ _ _)
    · rfl

noncomputable def prefixLT (f : Band) {F : Advice α Γ} (hF : F.IsLtAdvice) (blank : Γ) :
    Bent f.selector (prefixTransform f.selector.lengths F blank) :=
  let j := f.packingExponent hF.c
  let aligned := f.grid.eventually_aligned j
  prefixAtWidth f.selector hF blank (2^j) ((by decide : 2 ≤ 3).trans (f.packing hF.c).1)
    (f.packing hF.c).2 aligned.choose aligned.choose_spec

private def markedTrace (q : ℕ) [NeZero q] (hq : 3 ≤ q) (T : CArtTransducer α Δ) :=
  (TracePackets.source q hq T).map_embed (Option.map (Prod.fst : α × Bool → α))

private theorem markedTrace_spec (l : BoundedSelector) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (T : CArtTransducer α Δ) (w : Word α) (hw : w ≠ []) (t p : ℕ) :
    (markedTrace q hq T).comp ((endpoint l α).annotate w) t p =
      if t = q+3+(q-1)*p then some (SpeedupKx.compress q (word_to_config (T.advice w)) p)
      else none := by
  rw [markedTrace,map_embed_comp_word,
    show ((endpoint l α).annotate w).map Prod.fst = w from List.map_fst_zip (by simp)]
  exact TracePackets.source_spec q hq T w hw t p

/-- In particular, the `1/3` ray (width four) really carries every CART
trace, including the early trace values read on the horizontal segment. -/
def cart {f : Band} (s : Selector f) (T : CArtTransducer α Δ) : Bent s T.advice where
  q := 4
  κ := 7
  d := 1
  cutoff := 0
  width := by decide
  startup := by decide
  slack := by have := f.room; omega
  source := markedTrace 4 (by decide) T
  packets w _ hw := ⟨fun p => 7+3*p, fun p => ⟨le_rfl, Nat.add_le_add_left (le_max_left ..) _⟩,
    markedTrace_spec s.lengths 4 (by decide) T w hw⟩

private def zipBlock {q : ℕ} (inputs : (Fin q → Option Δ) × (Fin q → Option Γ)) :=
  fun j => (inputs.1 j).bind fun x => (inputs.2 j).map (fun y => (x,y))

omit [Alphabet α] [Alphabet Γ] [Alphabet Δ] in
private theorem zipBlock_spec (q : ℕ) (a : Advice α Δ) (b : Advice α Γ)
    (w : Word α) (p : ℕ) :
    zipBlock (SpeedupKx.compress q (word_to_config (a w)) p,
        SpeedupKx.compress q (word_to_config (b w)) p) =
      SpeedupKx.compress q (word_to_config (Advice.zip a b w)) p := by
  funext j
  by_cases hi : 0 ≤ (p:ℤ)*q+j ∧ (p:ℤ)*q+j < w.length <;>
    simp [zipBlock,SpeedupKx.compress,word_to_config,Advice.zip,hi]

/-- One producer, not two successive RT runs: locally join a trace packet
with the other packet of the same width, at the later of their two events. -/
def Bent.withTrace {f : Band} {s : Selector f} {adv : Advice α Γ}
    (e : Bent s adv) (hq : 3 ≤ e.q) (T : CArtTransducer α Δ) :
    Bent s (Advice.zip T.advice adv) where
  q := e.q
  κ := max (e.q+3) e.κ
  d := e.d
  cutoff := e.cutoff
  width := e.width
  startup := e.startup.trans (le_max_right ..)
  slack := e.slack
  source := (PacketJoin.C (markedTrace e.q hq T) e.source).map_project (Option.map zipBlock)
  packets w hn hw := by
    obtain ⟨release,window,emits⟩ := e.packets w hn hw
    refine ⟨fun p => max (e.q+3+(e.q-1)*p) (release p), ?_, ?_⟩
    · intro p
      have := window p
      dsimp only
      omega
    · intro t p
      rw [comp_of_map_project,PacketJoin.comp_spec_at _ _ _ (p : ℤ) _ _ _ _
        (fun t => markedTrace_spec s.lengths _ hq T w hw t p) (fun t => emits t p)]
      split
      · exact congrArg some (zipBlock_spec _ _ _ _ _)
      · rfl

/-- The band fixes a single marker for *every* trace and prefix machine. -/
noncomputable def tracePrefix (f : Band) (T : CArtTransducer α Δ) {F : Advice α Γ}
    (hF : F.IsLtAdvice) (blank : Γ) :
    Bent f.selector (Advice.zip T.advice (prefixTransform f.selector.lengths F blank)) :=
  (prefixLT f hF blank).withTrace (f.packing hF.c).1 T

end CellularAutomata.Fractional
