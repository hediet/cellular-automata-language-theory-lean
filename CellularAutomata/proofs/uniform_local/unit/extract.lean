import CellularAutomata.proofs.uniform_local.unit.strip
import CellularAutomata.proofs.uniform_local.unit.terms

/-!
# A lifted unit-edge cover gives ordinary two-stage advice

The right chain to half height forces a lower bound on the physical
column. From there the left chain cannot lose this bound, and its far
end forces the corresponding upper bound at every step. Follow this
chain on the strip. Each step supplies the last two letters via the
middle and right children. Only the initial cursor and a bounded prefix
need guessing; the RT graph selects a correct candidate.
-/

namespace CellularAutomata.UniformLocal.UnitRate

open FiniteStateTransducer Fractional
open Motion (move)

variable {α β Γ : Type} [Alphabet α] [Alphabet β] [Alphabet Γ]

namespace Scan

variable (T : Table (Option α) (Option β)) (K : ℕ)

abbrev Cursor := Lane K × T.Slot
abbrev Frame := Lane K → T.Event

private def next (c : Cursor T K) (j : Fin 3 × T.Slot) : Cursor T K :=
  (seat K (delta c.1+move j.1+1),j.2)

def machine (start : Cursor T K) : FiniteStateTransducer (Frame T K) β where
  Q := Cursor T K × Option β × β
  q0 := (start,none,default)
  δ s e :=
    match s.2.1 with
    | some b => (s.1,none,b)
    | none =>
      let z := decode T s.1.2 (e s.1.1)
      (next T K s.1 z.1,some (z.2.1.getD default),z.2.2.getD default)
  f := fun s => s.2.2

omit [Alphabet α] in
private theorem pair (start c : Cursor T K) (z : β) (v : Word (Frame T K)) (a b : Frame T K)
    (j : Fin 3 × T.Slot) (x y : β)
    (step : decode T c.2 (b c.1) = (j,some x,some y)) :
    (machine T K start).scanr_q (c,none,z) (v ++ [a,b]) =
      (machine T K start).scanr_q (next T K c j,none,x) v ++ [x,y] := by
  rw [scanr_q_append]
  have edge : (machine T K start).δ (c,none,z) b = (next T K c j,some x,y) := by
    simp only [machine,step];rfl
  change (machine T K start).scanr_q
      ((machine T K start).δ ((machine T K start).δ (c,none,z) b) a) v ++
      [(machine T K start).f ((machine T K start).δ ((machine T K start).δ (c,none,z) b) a),
        (machine T K start).f ((machine T K start).δ (c,none,z) b)] = _
  rw [edge]
  rfl

omit [Alphabet α] [Alphabet β] in
private theorem split_word (v : Word β) (len : 2 ≤ v.length) :
    ∃ x y, v.dropLast.getLast? = some x ∧ v.getLast? = some y ∧
      v.dropLast.dropLast ++ [x,y] = v := by
  have first : v.dropLast ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_dropLast];omega)
  have last : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨_,_,List.getLast?_eq_some_getLast first,List.getLast?_eq_some_getLast last,?_⟩
  rw [show [v.dropLast.getLast first,v.getLast last] = [v.dropLast.getLast first] ++
      [v.getLast last] from rfl,← List.append_assoc,List.dropLast_append_getLast first,
    List.dropLast_append_getLast last]

omit [Alphabet α] [Alphabet β] in
private theorem split_tape (v : Word α) (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ v.length) :
    v.take n = v.take (n-1-1) ++ [v[n-1-1],v[n-1]] := by
  rw [show [v[n-1-1],v[n-1]] = [v[n-1-1]] ++ [v[n-1]] from rfl,← List.append_assoc,
    ← List.take_succ_eq_append_getElem,show n-1-1+1 = n-1 by omega,
    ← List.take_succ_eq_append_getElem,show n-1+1 = n by omega]

variable {m : ℕ} {a b : Ink α m} {w : Word α} {v : Word (Target α Γ)}
  {U : Table (Option (Input α)) (Option (Target α Γ))} {t : ℕ} {p : ℤ} {i : U.Slot}

theorem recover (h : U.UnitEdges) (fixed : Anchors U a b) (pos : 0 < m)
    (start : Cursor U (2*m)) (hit : Hit U (paint a b w) v t p i)
    (pre : v.map Prod.fst <+: paint a b w) (hi : m ≤ t)
    (len : 2*t ≤ v.length ∧ v.length ≤ 2*t+1) (low : (t:ℤ) ≤ p+2*m) (z : Target α Γ) :
    let tape := strip (2*m) U.logCA (paint a b w)
    let c : Cursor U (2*m) := (seat (2*m) (p-t),i)
    ((machine U (2*m) start).scanr_q (c,none,z) (tape.take v.length)).drop (2*m+1) =
      v.drop (2*m+1) := by
  induction t generalizing v p i z with
  | zero => omega
  | succ t ih =>
    intro tape c
    have room : v.length ≤ tape.length := by
      simpa [tape] using pre.length_le
    by_cases endRow : m = t+1
    · rw [List.drop_eq_nil_of_le (by rw [scanr_q_len,List.length_take];omega),
        List.drop_eq_nil_of_le (by omega)]
    obtain ⟨l,r,prev,_,line⟩ := descend h hit (by omega)
    have high := upper h fixed pos hit pre hi len
    have seat_eq : delta c.1 = p-↑(t+1 : ℕ) := seated (by omega)
    obtain ⟨x,y,hx,hy,word⟩ := split_word v (by omega)
    rw [hx,hy] at line
    have endIndex : v.length-1 < (paint a b w).length := by
      rw [length_paint]; simp only [tape,advice_len,length_paint] at room;omega
    have event : tape[v.length-1] (c.1) = U.logCA.comp (paint a b w) (t+1) p := by
      rw [strip_at _ _ _ _ endIndex,seat_eq,show (v.length-1+1)/2 = t+1 by omega,
        show ↑(t+1 : ℕ)+(p-↑(t+1 : ℕ)) = p by omega]
    have step : decode U c.2 (tape[v.length-1] c.1) = (l,some x,some y) := by
      rw [event];exact line
    have short : v.dropLast.dropLast <+: v :=
      (List.dropLast_prefix _).trans (List.dropLast_prefix _)
    have recovers := ih prev ((short.map _).trans pre) (by omega)
      (by simp only [List.length_dropLast];omega) (by have := bounds l.1;omega) x
    have next_eq : next U (2*m) c l = (seat (2*m) (p+move l.1-t),l.2) := by
      rw [next,seat_eq,show p-↑(t+1 : ℕ)+move l.1+1 = p+move l.1-t by omega]
    rw [split_tape tape v.length (by omega) room,pair _ _ _ _ _ _ _ _ _ _ _ step,next_eq]
    have shorter : v.dropLast.dropLast.length = v.length-1-1 := by simp
    rw [← shorter,List.drop_append,recovers,scanr_q_len,List.length_take,
      min_eq_left (short.length_le.trans room),← List.drop_append,word]

end Scan

variable {A : Advice α Γ} {m : ℕ} (U : Table (Option (Input α)) (Option (Target α Γ)))
  (a b : Ink α m)

abbrev Guess := Scan.Cursor U (2*m) × (Fin (2*m+1) → Γ)

private def read (s : Scan.Cursor U (2*m)) :=
  ((colored a b).compose (strip (2*m) U.logCA)).compose (Scan.machine U (2*m) s).advice

private def candidate (g : Guess U (m := m)) : Advice α Γ :=
  ((clock (2*m+1) α).advice.zip (read U a b g.1)).map fun z =>
    if h : z.1.val < 2*m+1 then g.2 ⟨z.1,h⟩ else z.2.2

private theorem candidate_two (g : Guess U (m := m)) :
    Nonempty (candidate U a b g).IsTwoStageAdvice := by
  rw [← Advice.hasPacketStages_zero_iff]
  have steps : Advice.HasPacketStages 0 (read U a b g.1) :=
    ((paint_two a b).comp (strip_two _ _)).post (scanAsTwoStage _)
  exact ((clock_two _ _).zip steps).map _

private theorem choose_prefix (w : Word α) (s : Scan.Cursor U (2*m))
    (tail : ((read U a b s w).map Prod.snd).drop (2*m+1) = (A w).drop (2*m+1)) :
    ∃ g, candidate U a b g w = A w := by
  let f := fun j : Fin (2*m+1) => ((A w)[j.val]?).getD default
  refine ⟨(s,f),?_⟩
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hw : i < w.length := by simpa using hi
  simp only [candidate,Advice.map_apply,List.getElem_map,Advice.zip_apply,List.getElem_zip,
    clock_at _ _ _ hw,cap]
  split
  next h => simp [f,min_eq_left (by omega : i ≤ 2*m+1),List.getElem?_eq_getElem hi]
  next h =>
    have eq := congrArg (fun v => v[i-(2*m+1)]?) tail
    simpa only [List.getElem?_drop,Nat.add_sub_of_le (by omega : 2*m+1 ≤ i),
      List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (show i <
        (read U a b s w).length by simpa using hw),Option.map_some,Option.some.injEq] using eq

variable {U}

theorem twoStage_of_cover (graph : A.graph_language ∈ ℒ (CA_rt (α × Γ)))
    (h : U.UnitEdges)
    (cover : U.Covers (A.lift (Prod.fst : Input α → α)).retainInput) :
    Nonempty A.IsTwoStageAdvice := by
  obtain ⟨m,a,b,pos,fixed⟩ := anchors U
  apply Advice.twoStage_of_cover graph _ (candidate_two U a b)
  intro w _
  by_cases long : 2*m ≤ w.length
  · let B := (A.lift (Prod.fst : Input α → α)).retainInput
    have first : (B (paint a b w)).map Prod.fst = paint a b w := Advice.retainInput_fst _ _
    obtain ⟨p,i,hit,low⟩ := middle h cover fixed pos long first
    let start : Scan.Cursor U (2*m) := (seat (2*m) (p-↑(w.length/2)),i)
    have recovers := Scan.recover h fixed pos start hit (List.prefix_iff_eq_take.mpr
      (by rw [first,List.take_length])) (by omega)
      (by rw [advice_len,length_paint];omega) low default
    have whole : ((strip (2*m) U.logCA (paint a b w)).take w.length) =
        strip (2*m) U.logCA (paint a b w) := List.take_of_length_le (by simp)
    simp only [advice_len,length_paint,whole] at recovers
    apply choose_prefix U a b w start
    have out : (B (paint a b w)).map Prod.snd = A w := by
      rw [show B = (A.lift (Prod.fst : Input α → α)).retainInput from rfl,Advice.retainInput_snd]
      simp [Advice.lift]
    rw [← List.map_drop,← out,← List.map_drop]
    exact congrArg (List.map Prod.snd) recovers
  · apply choose_prefix U a b w default
    rw [List.drop_eq_nil_of_le (by simp;omega),List.drop_eq_nil_of_le (by simp;omega)]

set_option synthInstance.maxSize 512 in
theorem twoStage_of_rule (graph : A.graph_language ∈ ℒ (CA_rt (α × Γ)))
    (r : LocalRule (Option (Input α)) (Option (Target α Γ)) Bool)
    (h : (Queries.table r).UnitEdges)
    (ok : CellAutomaton.PreservesRtEndpointOn (A.lift (Prod.fst : Input α → α)).retainInput
      (fun _ => True) r.compile) : Nonempty A.IsTwoStageAdvice :=
  twoStage_of_cover graph h (Queries.covers r ok)

end CellularAutomata.UniformLocal.UnitRate
