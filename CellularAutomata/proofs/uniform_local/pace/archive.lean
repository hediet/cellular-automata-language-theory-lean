import CellularAutomata.proofs.uniform_local.pace.stream
import CellularAutomata.proofs.uniform_local.pace.delay

/-!
# Reading all affordable prefixes

Use one compiler on a freely marked alphabet. Only after its constants
are known do we choose a finite mesh of round-trip delays. Each request
can now be moved into the late band. Guessing a backward state supplies
the mark on the actual prefix read by the table; a final table removes
the delay inside the target computation.
-/

namespace CellularAutomata.UniformLocal.Pace

variable {α β I : Type}

def Archives (A : Advice α β) (rate C : ℕ) (F : I → Table (Option α) (Option (α × β))) :=
  ∀ (p s : Word α) (r : ℕ), r+C*s.length ≤ p.length →
    ∃ x ≤ p.length, rate*(p.length-x) ≤ p.length ∧
      ∃ i, endpoint (F i) (p.take x) = root ((A.retainInput (p ++ s)).take r)

namespace Delay

variable {C K n r s : ℕ}

private def grid (i : Fin K) : Fractional.Grid :=
  (⟨i.val,i.val+1,3*K,by omega,by omega⟩ : Fractional.Band).grid

private def threshold (K : ℕ) :=
  2*K + Finset.univ.sup (fun i : Fin K => (grid i).start)

private theorem place (pos : 0 < C) (scale : K = 4*C) (long : threshold K ≤ n)
    (paid : r+K*C*s ≤ n) :
    ∃ (i : Fin K) (a : ℕ) (late : Bool),
      (late = true → (grid i).selector n = a+1) ∧
      let d := if late then 1+3*a else 0
      C*(n-(d+r)) ≤ n ∧ d+r+C*s ≤ n := by
  have many : 0 < K := by omega
  have large : 2*K ≤ n := (Nat.le_add_right ..).trans long
  rw [mul_assoc] at paid
  by_cases near : C*(n-r) ≤ n
  · have := Nat.le_mul_of_pos_left (C*s) many
    exact ⟨⟨0,many⟩,0,false,by simp,by simp;omega⟩
  let q := K*(n-r)/n
  have four : 4 ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr
    rw [scale,mul_assoc];omega
  have small : q ≤ K := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    exact (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_left _ (by omega))
  let i : Fin K := ⟨q-2,by omega⟩
  have start : (grid i).start ≤ n :=
    (Finset.le_sup (f := fun i : Fin K => (grid i).start) (Finset.mem_univ i)).trans
      ((Nat.le_add_left ..).trans long)
  let b : Fractional.Band := ⟨i.val,i.val+1,3*K,by omega,by omega⟩
  have band := b.grid_contains start
  let l := (grid i).selector n
  change (q-2)*n < 3*K*l ∧ 3*K*l < (q-2+1)*n at band
  rw [Nat.add_mul,Nat.sub_mul,one_mul,mul_assoc 3 K l,Nat.mul_left_comm 3 K l] at band
  have rounded : q*n ≤ K*(n-r) ∧ K*(n-r) < q*n+n := by
    have rem := Nat.mod_lt (K*(n-r)) (by omega : 0 < n)
    have div := Nat.div_add_mod (K*(n-r)) n
    rw [mul_comm q];unfold q;omega
  have width := Nat.mul_le_mul_right n four
  have above : 0 < l := Nat.pos_of_ne_zero (by intro e;rw [e] at band;simp at band)
  let d := 1+3*(l-1)
  have gap : K*d + n ≤ K*(n-r) ∧ K*(n-r) ≤ K*d + 4*n := by
    rw [show d = 3*l-2 by unfold d;omega,Nat.mul_sub,mul_comm K 2]
    omega
  have fits : d+C*s ≤ n-r := by
    apply Nat.le_of_mul_le_mul_left _ many
    rw [Nat.mul_add];omega
  refine ⟨i,l-1,true,fun _ => (Nat.sub_add_cancel above).symm,?_⟩
  change C*(n-(d+r)) ≤ n ∧ d+r+C*s ≤ n
  refine ⟨?_,by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [← mul_assoc,← scale,show n-(d+r) = n-r-d by omega,Nat.mul_sub]
  omega

private def marked (α : Type) (i : Fin K) :=
  (Fractional.endpoint (grid i).selector α).retainInput

variable [Alphabet α] [Alphabet β]

private theorem two (α : Type) [Alphabet α] (i : Fin K) :
    Nonempty (marked α i).IsTwoStageAdvice := by
  have h : Advice.HasPacketStages 0 (Fractional.endpoint (grid i).selector α) :=
    .twoStage ((grid i).markerTwoStage α)
  have k := h.retainLift (id : α → α)
  rw [Fractional.endpoint_lift] at k
  exact (Advice.hasPacketStages_zero_iff _).mp k

private theorem shift (A : Advice α β) (p s : Word α) (i : Fin K) (a r : ℕ) (late : Bool)
    (tag : late = true → (grid i).selector p.length = a+1)
    (room : (if late then 1+3*a else 0)+r ≤ p.length) :
    let w := marked α i p ++ s.map (fun x => (x,false))
    (((both A).retainInput w).take ((if late then 1+3*a else 0)+r)).map (select late) =
      List.replicate (if late then 1+3*a else 0) none ++
        ((A.retainInput (p ++ s)).take r).map some := by
  intro w
  have raw : w.map Prod.fst = p ++ s := by
    rw [show w = marked α i p ++ _ from rfl,List.map_append,marked,Advice.retainInput_fst,
      List.map_map]
    exact congrArg (p ++ ·) (List.map_id _)
  rw [read A w r a late (by simp [w];omega) _,raw]
  intro on j le h
  rw [on] at room
  have hj : j < p.length := by simp at room;omega
  unfold w
  rw [List.getElem_append_left (by simpa using hj : j < (marked α i p).length)]
  simp only [marked,Advice.retainInput_apply,List.getElem_zip,Fractional.endpoint_get _ _ _ hj,
    tag on,Nat.add_left_inj]

end Delay

open Delay in
theorem archive {A : Advice α β} [Alphabet α] [Alphabet β]
    (h : A.IsUniformlyLocallySimulatable) (rate : ℕ) :
    ∃ C > 0, ∃ (I : Type) (_ : Alphabet I) (F : I → Table (Option α) (Option (α × β))),
      Archives A rate C F := by
  classical
  obtain ⟨C,pos,J,inst,G,run⟩ := stream (uniform h) rate
  let K := 4*C
  let _ : NeZero K := ⟨by unfold K;omega⟩
  choose L fin P prep using fun i : Fin K => Mesh.prepare (marked α i) (two α i)
  let Short := {v : Word (α × β) // v.length ≤ threshold K}
  let _ : Fintype Short := (List.finite_length_le _ (threshold K)).fintype
  let _ : Inhabited Short := ⟨⟨[],by simp⟩⟩
  let I := Short ⊕ (Σ i : Fin K, L i) × J × Bool
  let F : I → Table (Option α) (Option (α × β)) := Sum.elim
    (fun v => Mesh.constant α v.val)
    (fun z => ((P z.1.1 z.1.2).comp (G z.2.1)).comp (Retime.unpad (select z.2.2)))
  refine ⟨K*C,Nat.mul_pos (NeZero.pos _) pos,I,inferInstance,F,fun p s r paid => ?_⟩
  by_cases small : r ≤ threshold K
  · let v : Short := ⟨(A.retainInput (p ++ s)).take r,by rw [List.length_take];omega⟩
    exact ⟨p.length,le_rfl,by simp,.inl v,Mesh.fixed _ _⟩
  obtain ⟨i,a,late,tag,near,enough⟩ := place pos (K := K) rfl (by omega) paid
  let d := if late then 1+3*a else 0
  let w := marked α i p
  let u := s.map (fun x => (x,false))
  obtain ⟨x,lt,time,j,ok⟩ := run w u (d+r) (by omega) (by simpa [w,d] using near)
    (by simpa [w,u,d] using enough)
  rw [show w.length = p.length from advice_len ..] at lt time
  obtain ⟨k,init⟩ := prep i p (x+1) (by omega) lt
  have same : endpoint ((P i k).comp (G j)) (p.take (x+1)) = endpoint (G j) (w.take (x+1)) := by
    apply Probe.identify
    intro D
    rw [endpoint_eval,← (Table.comp_hom (G j) D _).some.trace_eq,endpoint_eval,
      List.length_take,List.length_take,show w.length = p.length from advice_len ..,
      min_eq_left lt,init]
  refine ⟨x+1,lt,time,.inr (⟨i,k⟩,j,late),?_⟩
  exact Retime.remove _ _ (same.trans ok) (shift A p s i a r late tag (by omega))

theorem endpoint_comp {σ : Type} [Alphabet β] {T : Table (Option σ) (Option α)}
    {w : Word σ} {v : Word α} (hit : endpoint T w = root v)
    (U : Table (Option α) (Option β)) : endpoint (T.comp U) w = endpoint U v := by
  apply Probe.identify
  intro C
  rw [endpoint_eval,← (Table.comp_hom U C T).some.trace_eq,← endpoint_eval,hit,endpoint_eval]
  by_cases ne : v = []
  · subst v
    rfl
  exact eval_root _ _ ne

/-- Moving readings arbitrarily close to the cut needs no extra suffix
slack. Apply the archive theorem just to the identity, with empty suffix,
then replay the original table on its exact input. -/
theorem Archives.late [Alphabet α] [Alphabet β] [Alphabet I] {A : Advice α β} {C : ℕ}
    {F : I → Table (Option α) (Option (α × β))} (h : Archives A 0 C F) (rate : ℕ) :
    ∃ (J : Type) (_ : Alphabet J) (G : J → Table (Option α) (Option (α × β))),
      Archives A rate C G := by
  obtain ⟨_,_,J,inst,T,copy⟩ := archive (letterwise_simulatable (id : α → α)) rate
  let strip := Retime.unpad (some ∘ (Prod.fst : α × α → α))
  refine ⟨J × I,inferInstance,fun z => ((T z.1).comp strip).comp (F z.2),fun p s r paid => ?_⟩
  obtain ⟨x,le,_,i,hit⟩ := h p s r paid
  obtain ⟨y,bound,time,j,raw⟩ := copy p [] x (by simpa using le)
  have atX : endpoint ((T j).comp strip) (p.take y) = root (p.take x) := by
    apply Retime.remove (d := 0) _ _ raw
    rw [← List.map_map, List.map_take, Advice.retainInput_fst, List.append_nil]
    rfl
  exact ⟨y,bound,time,(j,i),(endpoint_comp atX (F i)).trans hit⟩

theorem archive_fixed_slope [Alphabet α] [Alphabet β] {A : Advice α β}
    (h : A.IsUniformlyLocallySimulatable) :
    ∃ C > 0, ∀ rate, ∃ (I : Type) (_ : Alphabet I)
      (F : I → Table (Option α) (Option (α × β))), Archives A rate C F := by
  obtain ⟨C,pos,_,_,_,read⟩ := archive h 0
  exact ⟨C,pos,read.late⟩

end CellularAutomata.UniformLocal.Pace
