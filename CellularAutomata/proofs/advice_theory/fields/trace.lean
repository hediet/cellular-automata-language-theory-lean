import CellularAutomata.proofs.constructions.basic_fold
import CellularAutomata.proofs.uniform_local.pipelines

namespace CellularAutomata.Fields

open CellAutomaton

variable {α β : Type}

def mark (u : Word α) := u.mapIdx fun i x => (x,decide (i = 0))
def encode (us : List (Word α)) := us.flatMap mark

@[simp] theorem mark_len (u : Word α) : (mark u).length = u.length := by simp [mark]
@[simp] theorem mark_cons (x : α) (u : Word α) :
    mark (x::u) = (x,true)::u.map (fun y => (y,false)) := by
  apply List.ext_getElem (by simp)
  rintro (_|i) _ _ <;> simp [mark]

@[simp] theorem encode_cons (u : Word α) (us : List (Word α)) :
    encode (u::us) = mark u ++ encode us := rfl

variable [Alphabet α] [Alphabet β] (C : CArtTransducer α β)

private abbrev S := Bool × (foldCA C).Q × Bool × Option (β × Bool)

/-- Incoming pulses have priority over the local source. The fresh bit
marks exactly the first symbol of the winning trace. -/
private def send (s : S C) : Option (β × Bool) :=
  s.2.2.2.or (if s.1 then some ((foldCA C).project s.2.1,s.2.2.1) else none)

def restart : CArtTransducer (α × Bool) (β × Bool) where
  Q := S C
  embed x := (x.any Prod.snd,(foldCA C).embed (some (x.map Prod.fst,none)),true,none)
  δ l c r := (c.1,(foldCA C).δ (if c.1 then none else l.2.1) c.2.1 r.2.1,false,send C r)
  project s := (send C s).getD default

variable {w : Word (α × Bool)} {l : ℕ} {u : Word α}

def Field (w : Word (α × Bool)) (l : ℕ) (u : Word α) : Prop :=
  ∀ i (hi : i < u.length), word_to_config w (↑(l+i : ℕ)) = some (u[i],decide (i=0))

private theorem flag (h : Field w l u) (t i : ℕ) (hi : i < u.length) :
    ((restart C).nextt w t (↑(l+i : ℕ))).1 = decide (i=0) := by
  induction t with
  | zero =>
    change (word_to_config w (↑(l+i : ℕ))).any Prod.snd = _
    rw [h i hi]; rfl
  | succ t ih =>
    rw [nextt_succ,next_apply]; exact ih

private theorem folded (h : Field w l u) (t i : ℕ) (hi : i+t < u.length) :
    ((restart C).nextt w t (↑(l+i : ℕ))).2.1 =
      (foldCA C).nextt (FoldConfigQ C (C.embed_config (word_to_config u))) t i := by
  induction t generalizing i with
  | zero =>
    rw [nextt_zero,nextt_zero,FoldConfigQ_nonneg _ _ _ (by omega)]
    change (foldCA C).embed (some ((word_to_config w (↑(l+i : ℕ))).map Prod.fst,none)) =
      some (C.embed (word_to_config u i),C.embed (word_to_config u (-(i:ℤ)-1)))
    rw [h i hi,word_to_config_natcast_eq (by omega : i < u.length)]
    have neg : word_to_config u (-(i:ℤ)-1) = none := by
      unfold word_to_config; split <;> first | omega | rfl
    rw [neg];rfl
  | succ t ih =>
    let X := (restart C).nextt w t
    let Y := (foldCA C).nextt (FoldConfigQ C (C.embed_config (word_to_config u))) t
    rw [nextt_succ,next_apply,nextt_succ,next_apply]
    change (foldCA C).δ
      (if (X (↑(l+i : ℕ))).1 then none else (X (↑(l+i : ℕ)-1)).2.1)
      (X (↑(l+i : ℕ))).2.1 (X (↑(l+i : ℕ)+1)).2.1 =
      (foldCA C).δ (Y ((i:ℤ)-1)) (Y i) (Y ((i:ℤ)+1))
    unfold X Y
    rw [flag C h t i (by omega),ih i (by omega),
      show (↑(l+i : ℕ):ℤ)+1 = ↑(l+(i+1) : ℕ) by omega,ih (i+1) (by omega)]
    congr 1
    by_cases hz : i = 0
    · rw [ite_eq_left (by simp [hz])]
      exact (fold_nextt_neg C _ _ _ (by omega)).symm
    · rw [ite_eq_right (by simp [hz])]
      rw [show (↑(l+i : ℕ):ℤ)-1 = ↑(l+(i-1) : ℕ) by omega,ih (i-1) (by omega),
        Int.natCast_sub (by omega : 1 ≤ i)]
      rfl

private theorem quiet (h : Field w l u) (t i : ℕ) (pos : 0 < i) (hi : i+t < u.length) :
    send C ((restart C).nextt w t (↑(l+i : ℕ))) = none := by
  induction t generalizing i with
  | zero =>
    unfold send
    rw [flag C h 0 i hi,ite_eq_right (by simp [pos.ne'])]
    rfl
  | succ t ih =>
    unfold send
    rw [flag C h _ _ (by omega),nextt_succ,next_apply]
    change (send C ((restart C).nextt w t (↑(l+i : ℕ)+1))).or _ = _
    rw [show (↑(l+i : ℕ):ℤ)+1 = ↑(l+(i+1) : ℕ) by omega,ih _ (by omega) (by omega)]
    simp [pos.ne']

private theorem source (h : Field w l u) (t : ℕ) (ht : t < u.length) :
    send C ((restart C).nextt w t l) = some (C.trace u t, decide (t=0)) := by
  have incoming : ((restart C).nextt w t l).2.2 = (decide (t=0),none) := by
    cases t with
    | zero => rfl
    | succ t =>
      rw [nextt_succ,next_apply]
      change (false,send C ((restart C).nextt w t ((l:ℤ)+1))) = _
      rw [show (l:ℤ)+1 = ↑(l+1 : ℕ) by omega,quiet C h t 1 (by omega) (by omega)]
      rfl
  have hf := folded C h t 0 (by omega)
  have head := flag C h t 0 (by omega)
  rw [Nat.add_zero] at head hf
  rw [fold_nextt_spec _ _ _ _ (by omega)] at hf
  unfold send
  rw [head,incoming,hf]
  rfl

theorem trace_entry (h : Field w l u) (t : ℕ) (ht : t < u.length) :
    (restart C).trace w (l+t) = (C.trace u t, decide (t=0)) := by
  have relay (j : ℕ) (hj : j ≤ l) :
      send C ((restart C).nextt w (j+t) (↑(l-j : ℕ))) =
        some (C.trace u t, decide (t=0)) := by
    induction j with
    | zero => simpa using source C h t ht
    | succ j ih =>
      unfold send
      rw [show j.succ+t = j+t+1 by omega,nextt_succ,next_apply]
      change (send C ((restart C).nextt w (j+t) (↑(l-j.succ : ℕ)+1))).or _ = _
      rw [show (↑(l-j.succ : ℕ):ℤ)+1 = ↑(l-j : ℕ) by omega,ih (by omega)]
      rfl
  have hs := relay l le_rfl
  simp only [Nat.sub_self,Nat.cast_zero] at hs
  change (send C ((restart C).nextt w (l+t) 0)).getD default = _
  rw [hs];rfl

theorem trace_fields (us : List (Word α)) :
    (restart C).trace_rt (encode us) = encode (us.map C.trace_rt) := by
  suffices ∀ pre : Word (α × Bool),
      ((restart C).trace_rt (pre ++ encode us)).drop pre.length =
        encode (us.map C.trace_rt) by simpa using this []
  induction us with
  | nil => intro pre; simp [encode]
  | cons u us ih =>
    intro pre
    let w := pre ++ encode (u::us)
    have field : Field w pre.length u := by
      intro i hi
      have hin : pre.length+i < w.length := by simp [w];omega
      rw [word_to_config_natcast_eq hin]
      simp [w,List.getElem_append_right,List.getElem_append_left,hi,mark]
    let v := ((restart C).trace_rt w).drop pre.length
    have head : v.take u.length = mark (C.trace_rt u) := by
      apply List.ext_getElem (by simp [v,w])
      intro i _ hi
      have hit : i < u.length := by simpa using hi
      simp [v,mark,trace_rt,List.getElem_map,List.getElem_range,trace_entry C field i hit]
    change v = mark (C.trace_rt u) ++ encode (us.map C.trace_rt)
    rw [← List.take_append_drop u.length v,head]
    congr 1
    simpa [v,w,List.drop_drop,List.append_assoc] using ih (pre ++ mark u)

end CellularAutomata.Fields
