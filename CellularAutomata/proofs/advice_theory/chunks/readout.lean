import CellularAutomata.proofs.advice_theory.chunks.collect

/-! # A single packet layer decodes the concatenation

The raw input diagonal distinguishes the exterior. Interior cells wait
for both the diagonal and the capture; exterior cells need only the former.
The contract uses no choice of a distinguished preimage to read the data.
-/

namespace CellularAutomata

namespace Chunks

open CellAutomaton LocalHorizon PacketRestarts

variable {Γ : Type} [Alphabet Γ] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {v : Word (Option (Packet q Γ))} {y : Word Γ}

private def border (Γ : Type) [Alphabet Γ] : CArtTransducer (Option (Packet q Γ)) (Option Bool) :=
  (Normalize.raw q q hq (Option (Packet q Γ))).map_project (Option.map fun x => (x 0).isNone)

private def held (Γ : Type) [Alphabet Γ] :
    CArtTransducer (Option (Packet q Γ)) (Option (Packet q Γ)) :=
  (hold (border hq Γ) ⨂ collect (Packet q Γ)).map_project fun x =>
    x.1.bind fun outside => if outside then some (fun _ => none) else x.2

private def machine (Γ : Type) [Alphabet Γ] :
    PacketReadoutMachine (Option (Packet q Γ)) Γ where
  width := q
  width_ge_two := hq
  clock := (pulse (held hq Γ)).map_project Option.isSome
  data := (held hq Γ).map_project fun x i => (x.bind (· i)).getD default

private def Stops.time (s : Stops v y) (p : ℕ) :=
  if q*p < v.length then max (q+(q-1)*p) (s.pos p-p+1) else q+(q-1)*p

include hq in
private theorem held_at (s : Stops v y) (ne : v ≠ []) (p t : ℕ) :
    (held hq Γ).comp v t p =
      if s.time p ≤ t then some (block q y (q*p)) else none := by
  have raw (u) : (border hq Γ).comp v u p =
      if u = q+(q-1)*p then some (decide (v.length ≤ q*p)) else none := by
    simp only [border,comp_of_map_project,Normalize.raw_spec q hq le_rfl v ne]
    split
    · exact congrArg some (Bool.eq_iff_iff.mpr (by
        rw [Normalize.first_none_iff,decide_eq_true_eq]))
    · rfl
  simp only [held,comp_of_map_project,ca_zip_comp,hold_at _ _ _ _ _ raw t,Stops.time]
  by_cases hp : q*p < v.length
  · have inside := hp.trans_eq s.len.symm
    have left := (s.inside p inside).1
    simp only [hp,ite_true,max_le_iff,s.collected p inside]
    split
    · simp only [Option.bind_some,decide_eq_true_eq,not_le.mpr hp,ite_false]
      split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  · have blank : block q y (q*p) = fun _ => none := by
      funext i
      exact List.getElem?_eq_none (by rw [s.len];omega)
    simp only [hp,ite_false,blank]
    split <;> simp [le_of_not_gt hp]

include hq in
private theorem fires (s : Stops v y) (ne : v ≠ []) (p t : ℕ) :
    (machine hq Γ).clock.comp v t p = decide (t = s.time p) := by
  simp only [machine,comp_of_map_project,pulse_at _ v p _ (s.time p) (held_at hq s ne p)]
  split <;> simp_all

omit [Alphabet Γ] in
private theorem budget (s : Stops v y) (ne : v ≠ []) (p : ℕ)
    (hp : p < packetCount q v.length) :
    s.time p ≤ q+(q-1)*packetCount q v.length := by
  have inside := (Normalize.position_lt_count v ne p).mp hp
  have bound := s.bound p inside
  have deep := NeZero.pos q
  rw [Stops.time,ite_eq_left inside]
  exact max_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp.le) _) (by omega)

private theorem read_at {domain : Word (Option (Packet q Γ)) → Prop}
    (c : (machine hq Γ).RTContractOn domain) (valid : domain v)
    (s : Stops v y) : c.readout v = y := by
  apply List.ext_getElem (by rw [advice_len,s.len])
  intro i _ hi
  have inside : i < v.length := hi.trans_eq s.len
  have ne := List.ne_nil_of_length_pos (by omega : 0 < v.length)
  let p := i/q
  have pulse := c.fires v valid ne (s.time p) p
  rw [fires hq s ne] at pulse
  have eq : s.time p = c.time v p := by simpa using pulse
  rw [c.readout_getElem v i inside]
  change ((held hq Γ).map_project (fun x i => (x.bind (· i)).getD default)).comp v (c.time v p) p
    (⟨i%q,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin q) = _
  rw [← eq,comp_of_map_project,held_at hq s ne,ite_eq_left le_rfl]
  change y[q*(i/q)+i%q]?.getD default = _
  rw [Nat.div_add_mod,List.getElem?_eq_getElem hi]
  rfl

include hq in
theorem packed {α : Type} (T : Advice α (Option (Packet q Γ))) (A : Advice α Γ)
    (spec : ∀ w, Nonempty (Stops (T w) (A w))) :
    ∃ B : Advice (Option (Packet q Γ)) Γ,
      B.IsPacketReadoutOn (· ∈ Set.range T) ∧ T.compose B = A := by
  classical
  let run (v) (h : v ∈ Set.range T.f) : Stops v (A h.choose) :=
    Eq.mp (congrArg (fun x => Stops x (A h.choose)) h.choose_spec) (spec h.choose).some
  let time (v) := if h : v ∈ Set.range T.f then (run v h).time else fun _ => 0
  let c : (machine hq Γ).RTContractOn (· ∈ Set.range T) :=
    { startup := q
      startup_ge_width := le_rfl
      time := time
      fires := by
        intro v valid ne t p
        rw [show time v = (run v valid).time by simp only [time,dite_eq_left valid]]
        exact fires hq _ ne p t
      deadline := by
        intro v valid ne p hp
        rw [show time v = (run v valid).time by simp only [time,dite_eq_left valid]]
        exact budget _ ne p hp }
  exact ⟨c.readout,⟨_,c,fun _ _ => rfl⟩,
    advice_eq_iff (funext fun w => read_at hq c ⟨w,rfl⟩ (spec w).some)⟩

end Chunks

namespace Advice

variable {α Γ : Type} [Alphabet α] [Alphabet Γ] {A : Advice α Γ}

/-- Two-stage preparation followed by one readout, with no postprocessing. -/
def PreparedPacket (A : Advice α Γ) : Prop :=
  ∃ (X : Type) (_ : Alphabet X) (T : TwoStageAdvice α X) (B : Advice X Γ),
    B.IsPacketReadoutOn (· ∈ Set.range T.advice) ∧ T.advice.compose B = A

theorem IsChunked.prepared (h : A.IsChunked) : A.PreparedPacket := by
  obtain ⟨X,inst,T,f,spec⟩ := h
  let q := 2 + Finset.univ.sup (fun x => 2*(f x).length)
  have hq : 2 ≤ q := Nat.le_add_right ..
  let _ : NeZero q := ⟨by omega⟩
  let U := compose_two_stage (Chunks.prepare f q) T
  refine ⟨_,_,U,Chunks.packed hq _ _ ?_⟩
  intro w
  have length : ((T.advice w).flatMap f).length = (T.advice w).length := by
    rw [spec,advice_len,advice_len]
  have width (x) : 2*(f x).length ≤ q :=
    le_trans (Finset.le_sup (f := fun x => 2*(f x).length) (Finset.mem_univ x))
      (Nat.le_add_left ..)
  rw [show U.advice w = (Chunks.prepare f q).advice (T.advice w) from
    congrFun (compose_two_stage_spec ..) w,← spec]
  exact Chunks.stops f _ width length

theorem PreparedPacket.one (h : A.PreparedPacket) : HasPacketStages 1 A := by
  obtain ⟨X,inst,T,B,packet,rfl⟩ := h
  exact (HasPacketStages.twoStage ⟨T,rfl⟩).advance packet

end Advice
end CellularAutomata
