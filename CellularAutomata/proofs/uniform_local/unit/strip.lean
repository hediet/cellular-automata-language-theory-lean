import CellularAutomata.proofs.uniform_local.unit.labels
import CellularAutomata.proofs.advice_theory.packet_restarts.choice

/-!
# Two-stage access to a strip about the outgoing diagonal

Position `i` sees row `⌊(i+1)/2⌋` at bounded offsets about that same
column. The odd lane of the width-two readout uses one tick less delay.
The finite labels used to force the strip are also computed here.
-/

namespace CellularAutomata.UniformLocal.UnitRate

open CellAutomaton LocalHorizon Fractional

variable {α β : Type} [Alphabet α] [Alphabet β]

private def relay (C : CArtTransducer α β) (d : ℤ) : CArtTransducer α β where
  Q := C.Q × β
  embed x := (C.embed x,default)
  δ l m r :=
    (C.δ l.1 m.1 r.1,C.project (if d < 0 then l.1 else if d = 0 then m.1 else r.1))
  project := Prod.snd

omit [Alphabet α] in
private theorem relayed (C : CArtTransducer α β) (d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1)
    (w : Word α) (t : ℕ) (p : ℤ) :
    (relay C d).comp w (t+1) p = C.comp w t (p+d) := by
  have src (n : ℕ) (z : ℤ) : ((relay C d).nextt w n z).1 = C.nextt w n z := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [nextt_succ,next_apply,nextt_succ,next_apply]
      change C.δ _ _ _ = _
      rw [ih,ih,ih]
  rw [comp_apply,nextt_succ,next_apply,comp_apply]
  let v := (relay C d).nextt w t
  change C.project (if d < 0 then (v (p-1)).1 else if d = 0 then (v p).1 else (v (p+1)).1) = _
  unfold v
  rw [src,src,src]
  split_ifs <;> congr 2 <;> omega

omit [Alphabet α] in
private theorem delayed (C : CArtTransducer α β) (k : ℕ) (d : ℤ)
    (hd : -(k:ℤ) ≤ d ∧ d ≤ k) : ∃ E : CArtTransducer α β,
      ∀ w : Word α, ∀ t p, E.comp w (k+t) p = C.comp w t (p+d) := by
  induction k generalizing d with
  | zero =>
    refine ⟨C,fun w t p => ?_⟩
    rw [show d = 0 by omega,add_zero,zero_add]
  | succ k ih =>
    let e := max (-1) (min d 1)
    obtain ⟨E,eq⟩ := ih (d-e) (by unfold e;omega)
    refine ⟨relay E e,fun w t p => ?_⟩
    rw [show k+1+t = k+t+1 by omega,relayed _ _ (by unfold e;omega),eq,
      show p+e+(d-e) = p+d by omega]

abbrev Lane (K : ℕ) := Fin (2*K+1)

def delta {K : ℕ} (j : Lane K) : ℤ := (j.val:ℤ)-K

def seat (K : ℕ) (d : ℤ) : Lane K := ⟨min (d+K).toNat (2*K),by omega⟩

theorem seated {K : ℕ} {d : ℤ} (h : -(K:ℤ) ≤ d ∧ d ≤ K) : delta (seat K d) = d := by
  simp only [delta,seat];omega

def strip (K : ℕ) (C : CArtTransducer α β) : Advice α (Lane K → β) where
  f w := List.ofFn fun i : Fin w.length =>
    let t := (i.val+1)/2
    fun j => C.comp w t (t+delta j)
  len _ := List.length_ofFn

omit [Alphabet α] [Alphabet β] in
theorem strip_at (K : ℕ) (C : CArtTransducer α β) (w : Word α) (i : ℕ)
    (hi : i < w.length) (j : Lane K) :
    ((strip K C w)[i]'(by simpa)) j = C.comp w ((i+1)/2) (↑((i+1)/2)+delta j) := by
  simp only [strip,List.getElem_ofFn]

theorem strip_two (K : ℕ) (C : CArtTransducer α β) : Advice.HasPacketStages 0 (strip K C) := by
  choose E eq using fun (b : Fin 2) (j : Lane K) => delayed C (K+2-b.val)
    (b.val+delta j) (by unfold delta;omega)
  let D := ProdCA fun b => ProdCA (E b)
  let R := readout 2 (RTCut.ray 2 (K+2) (by decide) (by omega) α) D
  have same : R = strip K C := by
    apply advice_eq_iff
    funext w
    apply List.ext_getElem (by simp)
    intro i hi _
    have hw : i < w.length := by simpa using hi
    funext j
    rw [strip_at _ _ _ _ hw,readout_getElem _ _ _ _ _ hw]
    let b : Fin 2 := ⟨i%2,by omega⟩
    simp only [D,ProdCA.comp]
    change (E b j).comp w (K+2+(2-1)*(i/2)) ↑(i/2) = _
    have time : K+2+(2-1)*(i/2) = K+2-b.val+(i+1)/2 := by unfold b;dsimp;omega
    rw [time,eq]
    congr 1
    unfold b;dsimp;omega
  rw [← same]
  exact .twoStage (RTCut.on_ray (by decide) (by omega) D).some

def cap (N n : ℕ) : Fin (N+1) := ⟨min n N,by omega⟩

def clock (N : ℕ) (α : Type) : CArtTransducer α (Fin (N+1)) where
  Q := Fin (N+1)
  embed _ := 0
  δ _ q _ := cap N (q.val+1)
  project := id

theorem clock_at (N : ℕ) (w : Word α) (i : ℕ) (hi : i < w.length) :
    ((clock N α).advice w)[i]'(by simpa) = cap N i := by
  have val (t : ℕ) : (clock N α).nextt w t 0 = cap N t := by
    induction t with
    | zero => simp [clock,cap,embed_config]
    | succ t ih =>
      rw [nextt_succ,next_apply]
      change cap N ((clock N α |>.nextt w t 0).val+1) = _
      rw [ih]
      exact Fin.ext (by simp only [cap];omega)
  simp only [CArtTransducer.advice,trace_rt,List.getElem_map,List.getElem_range]
  exact val _

theorem clock_two (N : ℕ) (α : Type) [Alphabet α] :
    Advice.HasPacketStages 0 (clock N α).advice :=
  .twoStage ⟨_,ca_to_two_stage_advice_eq _⟩

private def back (N : ℕ) (α : Type) : FiniteStateTransducer α (Fin (N+1)) where
  Q := Fin (N+1) × Fin (N+1)
  q0 := (0,0)
  δ s _ := (cap N (s.1.val+1),s.1)
  f := Prod.snd

private theorem back_at (N : ℕ) (w : Word α) (i : ℕ) (hi : i < w.length) :
    ((back N α).advice w)[i]'(by simpa) = cap N (w.length-1-i) := by
  have val (v : Word α) : ((back N α).scanr_reduce v).1 = cap N v.length := by
    induction v with
    | nil => simp [cap,back]
    | cons x v ih =>
      rw [FiniteStateTransducer.scanr_reduce_cons,List.length_cons]
      change cap N (((back N α).scanr_reduce v).1.val+1) = _
      rw [ih]
      exact Fin.ext (by simp only [cap];omega)
  refine (FiniteStateTransducer.scanr_get'_eq1 (M := back N α) w ⟨i,hi⟩).trans ?_
  change ((back N α).scanr_reduce (w.drop (i+1))).1 = _
  rw [val,List.length_drop,show w.length-(i+1) = w.length-1-i by omega]

def colored {m : ℕ} (a b : Ink α m) : Advice α (Input α) := ⟨paint a b,length_paint a b⟩

theorem paint_two {m : ℕ} (a b : Ink α m) : Advice.HasPacketStages 0 (colored a b) := by
  let raw := CArtTransducer.advice (ca_trace_id_word α)
  have h : Advice.HasPacketStages 0 raw := .twoStage ⟨_,ca_to_two_stage_advice_eq _⟩
  have k : Advice.HasPacketStages 0 (back (2*m) α).advice := .twoStage (scanAsTwoStage _)
  let C := raw.zip ((clock (2*m) α).advice.zip (back (2*m) α).advice)
  let f := fun z : α × Fin (2*m+1) × Fin (2*m+1) =>
    (z.1,tone a z.2.1.val,tone b z.2.2.val)
  have clip (v : Ink α m) (i : ℕ) : tone v (cap (2*m) i).val = tone v i := by
    by_cases lt : i < 2*m
    · simp [cap,min_eq_left lt.le]
    simp only [cap,tone]
    split_ifs <;> first | rfl | omega
  have same : C.map f = colored a b := by
    apply advice_eq_iff
    funext w
    apply List.ext_getElem (by simp)
    intro i hi _
    have hw : i < w.length := by simpa using hi
    have original : raw w = w := congrFun ca_trace_id_scan_temporal _
    simp only [C,Advice.map_apply,Advice.zip_apply,List.getElem_map,List.getElem_zip,
      f,clock_at _ _ i hw,back_at _ _ i hw,original,clip,colored,paint,List.getElem_ofFn,Fin.getElem_fin,
      show (w.length:ℤ)-1-i = ↑(w.length-1-i) by omega]
  rw [← same]
  exact (h.zip ((clock_two _ _).zip k)).map f

end CellularAutomata.UniformLocal.UnitRate
