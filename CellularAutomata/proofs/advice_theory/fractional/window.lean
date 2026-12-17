import CellularAutomata.proofs.advice_theory.fractional.tags

namespace CellularAutomata.Fractional.Echo

open CellAutomaton LocalHorizon MarkedPrefix

def Frame (v : Word Tag) (a b : ℕ) : Prop :=
  returnBit (tag v a) ∧ a ≤ b ∧ launch (tag v b) ∧ v.length = 3+2*b+4*(b-a)

private theorem unique {w : Word Bool} {b c : ℕ}
    (hb : launch (tag (scan.advice w) b)) (hc : launch (tag (scan.advice w) c)) : b = c := by
  obtain ⟨hb,nb⟩ := (tag_eq w b).2.1.mp hb
  obtain ⟨hc,nc⟩ := (tag_eq w c).2.1.mp hc
  rcases lt_trichotomy b c with h|h|h
  · exact (nb ⟨c,h,hc⟩).elim
  · exact h
  · exact (nc ⟨b,h,hb⟩).elim

private theorem bounds {w : Word Bool} {a b : ℕ} (fr : Frame (scan.advice w) a b)
    (p : ℕ) (hp : (tag (scan.advice w) p).1) : a ≤ p ∧ p < b := by
  obtain ⟨ha,sa,_⟩ := (tag_eq w a).2.2.mp fr.1
  obtain ⟨_,nb⟩ := (tag_eq w b).2.1.mp fr.2.2.1
  obtain ⟨⟨c,hc,bc⟩,np⟩ := (tag_eq w p).1.mp hp
  constructor
  · by_contra! h; exact np ⟨a,h,ha,sa⟩
  · by_contra! h; exact nb ⟨c,by omega,bc⟩

open Classical in
private noncomputable def last (v : Word Tag) :=
  if h : ∃ b, launch (tag v b) then h.choose else 0

private theorem last_eq {w : Word Bool} {b : ℕ} (hb : launch (tag (scan.advice w) b)) :
    last (scan.advice w) = b := by
  unfold last
  split
  next h => exact unique h.choose_spec hb
  next h => exact (h ⟨b,hb⟩).elim

noncomputable def horizon : RealizableHorizon Tag
    (fun v => v ∈ Set.range scan.advice.f ∧ test.trace v (v.length-1)) where
  time v p := if (tag v p).1 then 2+last v+2*(last v-p) else 2+p
  clock := clock
  fires := by
    rintro _ ⟨⟨w,rfl⟩,ok⟩ hne t p
    obtain ⟨a,b,ha,hab,hb,hn⟩ := (test_eq _ hne).mp ok
    apply Bool.eq_iff_iff.mpr
    rw [clock_eq _ hne,decide_eq_true_eq,last_eq hb]
    split
    next hp =>
      have hpb := (bounds (a := a) (b := b) ⟨ha,hab,hb,hn⟩ p hp).2
      simp only [hp,true_and,Bool.true_eq_false,and_false,or_false]
      constructor
      · rintro ⟨c,_,hc,h⟩
        rwa [unique hc hb] at h
      · exact fun h => ⟨b,hpb.le,hb,h⟩
    next hp => simp [hp]

theorem budget : RTAdmissibleHorizon 2 2 horizon := by
  refine ⟨by decide,le_rfl,?_⟩
  rintro _ ⟨⟨w,rfl⟩,ok⟩ hne p hp
  obtain ⟨a,b,ha,hab,hb,hn⟩ := (test_eq _ hne).mp ok
  simp only [horizon,last_eq hb,packetCount_of_pos 2 _ (List.length_pos_of_ne_nil hne)] at *
  split
  next h =>
    have := bounds (a := a) (b := b) ⟨ha,hab,hb,hn⟩ p h
    omega
  next => omega

/-- An arbitrary packet-valued two-way CA, sampled on a receding line
anchored by the last two even marks. Off the guard, output a constant. -/
noncomputable def sample {Γ : Type} (C : CArtTransducer Tag (Fin 2 → Γ)) (blank : Γ) :=
  scan.advice.compose (guarded test (readout 2 horizon C) blank)

noncomputable def sample_closed {Γ : Type} [Alphabet Γ]
    (C : CArtTransducer Tag (Fin 2 → Γ)) (blank : Γ) : (sample C blank).rt_closed :=
  guarded_closed scan.advice
    (scan_singleStageAt ⟨0,1,2,by decide,by decide⟩ scan).sound.some test horizon C budget blank

def stream : CArtTransducer Tag (Fin 2 → Bool) :=
  { DelayedReflection.ca Tag with
    project := fun s _ => s.lower.elim false (fun x => x.2.2.2) }

noncomputable def witness := sample stream false

theorem read {w : Word Bool} {a b : ℕ} (fr : Frame (scan.advice w) a b)
    (p : ℕ) (hp : (tag (scan.advice w) p).1)
    (i : ℕ) (hi : i = p+(2+b+2*(b-p))) (hin : i < w.length) :
    (witness w)[2*p]'(by have := bounds fr p hp; simp;omega) = w[i] := by
  have := bounds fr p hp
  have hne : scan.advice w ≠ [] := List.ne_nil_of_length_pos (by have := fr.2.2.2; omega)
  have ok := (test_eq _ hne).mpr ⟨a,b,fr⟩
  have eq : witness w = readout 2 horizon stream (scan.advice w) := by
    change (if test.trace (scan.advice w) ((scan.advice w).length-1) then _ else _) = _
    rw [ite_eq_left ok]
  rw [List.getElem_of_eq eq, readout_getElem _ _ _ _ _ (by simp;omega)]
  have ht : horizon.time (scan.advice w) (2*p/2) = 2+b+2*(b-p) := by
    simp [horizon,hp,last_eq fr.2.2.1]
  rw [ht,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  change ((DelayedReflection.ca Tag).nextt (scan.advice w) (2+b+2*(b-p)) p).lower.elim
    false (fun x => x.2.2.2) = _
  rw [DelayedReflection.lower_spec, show (p:ℤ)+↑(2+b+2*(b-p) : ℕ) = ↑i by omega,
    word_to_config_natcast_eq (by simpa using hin : i < (scan.advice w).length)]
  exact payload w i hin

end CellularAutomata.Fractional.Echo
