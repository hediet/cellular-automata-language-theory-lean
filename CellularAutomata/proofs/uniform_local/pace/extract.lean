import CellularAutomata.proofs.uniform_local.pace.corridor
import CellularAutomata.proofs.uniform_local.unit.strip
import CellularAutomata.proofs.advice_theory.chunks.prompt
import CellularAutomata.proofs.advice_theory.fractional.log_marker

/-!
# Bounded lag gives ordinary two-stage advice

Read the even entries of the strip. Each records one physical step,
not one target step. The chunks can have different sizes, but the
height bound keeps their cumulative deficit bounded, so the prompt
decoder applies. The RT graph selects a cursor and a bounded suffix.
-/

namespace CellularAutomata.UniformLocal.Pace

open UnitRate (Input Target paint colored strip Lane seat delta seated cap)
open Chunks.Log (play Prompt)
open Motion (move)

variable {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ]

namespace Reader

variable (T : Table (Option α) (Option β)) (K : ℕ)

abbrev Cursor := Option (Fin (K+3) × Lane K × T.Slot)

def cursor (d : ℕ) (x : ℤ) (i : T.Slot) : Cursor T K :=
  some (cap (K+2) d,seat K x,i)

def feed (w : Word α) (j : ℕ) (l : Lane K) : T.Event :=
  let t := (j+1)/2
  T.logCA.comp w t (t+delta l)

def step : Cursor T K → (Lane K → T.Event) → Cursor T K × Word β
  | none,_ => (none,[])
  | some (d,l,i),e =>
    if d.val = 0 then
      let c := instruction T i (e l)
      (c.1.bind (fun j => cursor T K 1 (delta l+move j.1+1) j.2),c.2)
    else (some (cap (K+2) (d.val-1),l,i),[])

variable (w : Word α) (L : ℕ)

def Reads (n : ℕ) (c : Cursor T K) (v : Word β) :=
  play (step T K) (feed T K w) n c = v ∧ Prompt (step T K) (feed T K w) L n c

private theorem advance {n : ℕ} {c u : Cursor T K} {v z : Word β}
    (link : step T K c (feed T K w n) = (u,z)) (prev : Reads T K w L n u v)
    (bound : n+1 ≤ (v ++ z).length + L) : Reads T K w L (n+1) c (v ++ z) := by
  simp only [Reads,Prompt,play,link,prev.1,prev.2,bound,and_self]

theorem halted (n : ℕ) (small : n ≤ L) : Reads T K w L n none [] := by
  induction n with
  | zero => exact ⟨rfl,by rw [Prompt];trivial⟩
  | succ n ih => exact advance T K w L (z := []) rfl (ih (by omega)) (by simpa using small)

theorem wait {n : ℕ} {x : ℤ} {i : T.Slot} {v : Word β} (d : ℕ) (hd : d ≤ K+2)
    (prev : Reads T K w L n (cursor T K 0 x i) v) (bound : n+d ≤ v.length+L) :
    Reads T K w L (n+d) (cursor T K d x i) v := by
  induction d with
  | zero => exact prev
  | succ d ih =>
    have link : step T K (cursor T K (d+1) x i) (feed T K w (n+d)) =
        (cursor T K d x i,[]) := by simp [step,cursor,cap,min_eq_left hd]
    simpa only [List.append_nil,Nat.add_assoc] using advance T K w L link (ih (by omega) (by omega))
      (by rw [List.append_nil];omega)

private theorem event (t : ℕ) (p : ℤ) (i : T.Slot) (pos : -(K:ℤ) ≤ p-t ∧ p-t ≤ K) :
    let c := instruction T i (T.logCA.comp w t p)
    step T K (cursor T K 0 (p-t) i) (feed T K w (2*t)) =
      (c.1.bind (fun j => cursor T K 1 (p-↑t+move j.1+1) j.2),c.2) := by
  simp [step,cursor,cap,feed,seated pos,show (2*t+1)/2 = t by omega]

theorem read (space : K+2 ≤ L) {t : ℕ} {p : ℤ} {i : T.Slot}
    (hit : Inside T w K t p i) :
    Reads T K w L (2*t+1) (cursor T K 0 (p-t) i) (contents T w t p i) := by
  have ready := hit.ready
  induction t generalizing p i with
  | zero =>
    rw [Inside] at hit
    have link := event T K w 0 p i (by simpa)
    change step T K _ _ = (none,contents T w 0 p i) at link
    exact advance T K w L link (halted T K w L 0 (by omega)) (by simp;omega)
  | succ t ih =>
    rw [Inside] at hit
    obtain ⟨lo,hi,_,stop,prev⟩ := hit
    have link := event T K w (t+1) p i ⟨lo,hi⟩
    have out := output T w t p i
    dsimp only at link out
    rw [out] at ready ⊢
    cases ref : (instruction T i (T.logCA.comp w (t+1) p)).1 with
    | none =>
      rw [ref,Option.bind_none] at link
      rw [Option.elim_none]
      have := stop ref
      exact advance T K w L link (halted T K w L _ (by omega)) (by omega)
    | some j =>
      have before := prev j ref
      rw [ref,Option.bind_some,show p-↑(t+1 : ℕ)+move j.1+1 = p+move j.1-t by omega] at link
      rw [ref,Option.elim_some] at ready
      rw [Option.elim_some]
      have prior := wait T K w L 1 (by omega) (ih before before.ready)
        (by have := before.ready;omega)
      rw [show 2*(t+1) = 2*t+1+1 by omega] at link ⊢
      exact advance T K w L link prior (by omega)

end Reader

open Reader

variable {A : Advice α Γ} {U : Table (Option (Input α)) (Option (Target α Γ))}

set_option synthInstance.maxSize 512 in
theorem twoStage_of_cover (graph : A.graph_language ∈ ℒ (CA_rt (α × Γ)))
    (lag : U.BoundedLag)
    (cover : U.Covers (A.lift (Prod.fst : Input α → α)).retainInput) :
    Nonempty A.IsTwoStageAdvice := by
  obtain ⟨W⟩ := window U lag
  let K := 4*W.m
  let L := W.tail + K + 3
  let B := (colored W.a W.b).compose (strip K U.logCA)
  have two : Nonempty B.IsTwoStageAdvice := (Advice.hasPacketStages_zero_iff _).mp
    ((UnitRate.paint_two W.a W.b).comp (UnitRate.strip_two K U.logCA))
  let tape := fun w => feed U K (paint W.a W.b w)
  have eq (w) : B w = (List.range w.length).map (tape w) := by
    change strip K U.logCA (paint W.a W.b w) = _
    apply List.ext_getElem (by simp)
    intro i _ hi
    funext j
    rw [UnitRate.strip_at _ _ _ _ (by simpa using hi),List.getElem_map,List.getElem_range]
    rfl
  let G := Cursor U K × (Σ l : Fin (W.tail+1), Fin l.val → Γ)
  choose D stage ok using fun g : G => Chunks.Log.twoStage (step U K) Prod.snd
    (List.ofFn g.2.2) two tape eq g.1 L
  apply Advice.twoStage_of_cover graph D stage
  intro w ne
  suffices ∃ c z, Reads U K (paint W.a W.b w) L w.length c z ∧
      ∃ u, List.length u ≤ W.tail ∧ z.map Prod.snd ++ u = A w by
    obtain ⟨c,z,read,u,size,whole⟩ := this
    let g : G := (c,⟨⟨u.length,by omega⟩,u.get⟩)
    refine ⟨g,ok g w ne read.2 (A w) (advice_len ..) ?_⟩
    change (play (step U K) (feed U K (paint W.a W.b w)) w.length c).map Prod.snd ++
      List.ofFn u.get = A w
    rw [read.1,List.ofFn_get,whole]
  by_cases long : W.cutoff ≤ w.length
  · obtain ⟨p,i,z,hit,size,whole⟩ := W.recover cover long
    let r := w.length/2-(2*W.m+1)
    let d := w.length-(2*r+1)
    have count : 2*r+1+d = w.length := by
      have := List.length_pos_of_ne_nil ne
      unfold d r;omega
    have hd : d ≤ K+2 := by unfold d r K;omega
    have ready := hit.ready
    have init := Reader.read U K (paint W.a W.b w) L (by unfold L;omega) hit
    have budget : K ≤ W.tail := by unfold K Window.tail Window.cutoff;omega
    have result := wait U K (paint W.a W.b w) L d hd init (by unfold L K at *;omega)
    rw [count] at result
    exact ⟨_,_,result,z,size,whole⟩
  · have small : w.length ≤ W.tail := by unfold Window.tail;omega
    exact ⟨none,[],halted U K _ L _ (by unfold L;omega),A w,by simpa,rfl⟩

/-- The restriction cannot be removed just by choosing a better table:
even the chunked logarithmic marker has no bounded-lag lifted cover. -/
theorem log_marker_lag (α : Type) [Alphabet α] :
    (Advice.log_marker α).IsChunked ∧
    ∀ T : Table (Option (Input α)) (Option (Target α Bool)),
      T.Covers ((Advice.log_marker α).lift (Prod.fst : Input α → α)).retainInput →
      ¬T.BoundedLag := by
  have h : Fractional.WithRestarts (Advice.log_marker α) :=
    .old (Fractional.singleStage_subset_finiteStage
      ⟨_,Fractional.logMarker_singleStage α⟩)
  refine ⟨Fractional.restartable_iff_chunked.mp h,fun T cover lag => ?_⟩
  exact Advice.log_marker_not_two_stage.false
    (twoStage_of_cover ((Advice.log_marker α).graph_language_in_ca_rt h.uniform.toRtClosed)
      lag cover).some

end CellularAutomata.UniformLocal.Pace
