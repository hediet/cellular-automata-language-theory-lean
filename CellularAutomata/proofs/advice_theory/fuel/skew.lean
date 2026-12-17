import CellularAutomata.proofs.advice_theory.fuel.counters
import CellularAutomata.proofs.basic

/-!
# Unary counter networks on the infinite line

Register `i` has a single bit at the position equal to its value. The origin
therefore sees all zero tests. Its commands move right at unit speed: round
`k` reaches position `p` at `1+p+2*k`. At that tick the previous round's
left, center and right bits are three, two and one ticks old, respectively.

The loading wave counts initial zeros, using the first exterior cell as a
virtual delimiter if necessary. No length or end-of-computation signal is
supplied to the automaton.
-/

namespace CellularAutomata.Fuel.Skew

open CellAutomaton

variable (P : Net Unit Unit)

private abbrev Bits := P.R → Bool
private abbrev Command := P.Q × Bits P
private abbrev Header := Bool ⊕ Command P
private abbrev Pulse := Header P × Bits P

private def control : Header P → P.Q
  | .inl _ => P.start
  | .inr a => (P.command a.1 a.2).1

private def bits (e : Option (Pulse P)) : Bits P :=
  (e.map Prod.snd).getD (fun _ => false)

private def shift (root : Bool) (l c r : Bits P) : Op P.R → Bool
  | .zero => root
  | .copy i => c i
  | .inc i => !root && l i
  | .dec i => r i || (root && c i)

private def update (a : Command P) (root : Bool) (l c r : Option (Pulse P)) : Pulse P :=
  (.inr a,fun i => shift P root (bits P l) (bits P c) (bits P r) ((P.command a.1 a.2).2 i))

private def load (raw : Option Bool) (root seen : Bool) : Pulse P :=
  let hit := decide (raw ≠ some false)
  (.inl (seen || hit),fun i => if (P.load i).isSome then !seen && hit else root)

private def source (raw : Option Bool) (seed : Bool) (c r : Option (Pulse P)) :=
  if seed then some (load P raw true false)
  else c.map fun e => update P (control P e.1,e.2) true none c r

private def relay (raw : Option Bool) (incoming l c r : Option (Pulse P)) :=
  incoming.map fun e => match e.1 with
    | .inl seen => load P raw false seen
    | .inr a => update P a false l c r

private structure Cell (E : Type) where
  raw : Option Bool
  seed : Bool
  now : Option E
  prev : Option E
  past : Option E
  deriving DecidableEq, Inhabited, Fintype

private def result (e : Option (Pulse P)) : Bool :=
  e.any fun a => P.done (control P a.1) && a.2 (P.out ())

def machine : CellAutomaton (Option Bool) Bool where
  Q := Cell (Pulse P)
  alphabetQ := by
    letI : DecidableEq (Pulse P) := inferInstance
    exact {}
  embed a := ⟨a,true,none,none,none⟩
  δ l c r :=
    let e := if l.raw.isNone && c.raw.isSome then source P c.raw c.seed c.prev r.now
             else relay P c.raw l.now l.past c.prev r.now
    ⟨c.raw,false,e,c.now,c.prev⟩
  project c := result P c.now || result P c.prev

private def cell (w : Word Bool) (t : ℕ) (z : ℤ) : Cell (Pulse P) :=
  (machine P).nextt w t z

private def pulse (w : Word Bool) (t p : ℕ) := (cell P w t p).now

private theorem raw (w : Word Bool) (t : ℕ) (z : ℤ) :
    (cell P w t z).raw = word_to_config w z := by
  induction t with
  | zero => rfl
  | succ t ih => unfold cell; rw [nextt_succ,next_apply]; exact ih

private theorem raw_nat (w : Word Bool) (t p : ℕ) : (cell P w t p).raw = w[p]? := by
  rw [raw]
  by_cases h : p < w.length
  · rw [word_to_config_natcast_eq h,List.getElem?_eq_getElem h]
  · simp [word_to_config,h]

private theorem seed (w : Word Bool) (t : ℕ) :
    (cell P w t 0).seed = decide (t = 0) := by
  cases t with
  | zero => rfl
  | succ t => unfold cell; rw [nextt_succ,next_apply]; rfl

private theorem prev (w : Word Bool) (t p : ℕ) :
    (cell P w t p).prev = pulse P w (t-1) p := by
  cases t with
  | zero => rfl
  | succ t => unfold cell; rw [nextt_succ,next_apply]; rfl

private theorem past (w : Word Bool) (t p : ℕ) :
    (cell P w t p).past = pulse P w (t-2) p := by
  cases t with
  | zero => rfl
  | succ t => unfold cell; rw [nextt_succ,next_apply]; exact prev P w t p

private theorem origin {w : Word Bool} (hw : w ≠ []) (t : ℕ) :
    pulse P w (t+1) 0 =
      source P w[0]? (decide (t=0)) (pulse P w (t-1) 0) (pulse P w t 1) := by
  unfold pulse cell
  rw [nextt_succ,next_apply]
  change (if (cell P w t (-1)).raw.isNone && (cell P w t 0).raw.isSome then
    source P (cell P w t 0).raw (cell P w t 0).seed (cell P w t 0).prev
      (pulse P w t 1) else _) = _
  have hl : (cell P w t (-1)).raw = none := by rw [raw]; simp [word_to_config]
  have h0 := raw_nat P w t 0
  rw [Nat.cast_zero] at h0
  have hp := prev P w t 0
  rw [Nat.cast_zero] at hp
  rw [hl,h0,seed,hp]
  rw [List.getElem?_eq_getElem (List.length_pos_iff.mpr hw)]
  rfl

private theorem right (w : Word Bool) (t p : ℕ) :
    pulse P w (t+1) (p+1) = relay P w[p+1]? (pulse P w t p)
      (pulse P w (t-2) p) (pulse P w (t-1) (p+1)) (pulse P w t (p+2)) := by
  unfold pulse cell
  rw [nextt_succ,next_apply,show (↑(p+1:ℕ):ℤ)-1 = p by omega,
    show (↑(p+1:ℕ):ℤ)+1 = ↑(p+2:ℕ) by omega]
  change (if (cell P w t p).raw.isNone && (cell P w t (↑(p+1:ℕ))).raw.isSome then _
    else relay P (cell P w t (↑(p+1:ℕ))).raw (pulse P w t p) (cell P w t p).past
      (cell P w t (↑(p+1:ℕ))).prev (pulse P w t (p+2))) = _
  rw [raw_nat,raw_nat,past,prev]
  by_cases h : p < w.length
  · rw [List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_eq_none (show w.length ≤ p by omega),
      List.getElem?_eq_none (show w.length ≤ p+1 by omega)]
    rfl

private def encode (x : Row P.R) (p : ℕ) : Bits P := fun i => decide (x i = p)

private def tag (s : P.Cfg) : Command P := (s.1,zeros s.2)

private theorem at_root (s : P.Cfg) (h j : Header P) :
    update P (tag P s) true none (some (h,encode P s.2 0)) (some (j,encode P s.2 1)) =
      (.inr (tag P s),encode P (P.next s).2 0) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [update,tag,encode,Net.next,bits,Option.map_some,Option.getD_some,decide_eq_true_eq]
  cases (P.command s.1 (zeros s.2)).2 i <;> simp [shift,Op.eval,encode]
  omega

private theorem away (s : P.Cfg) (p : ℕ) (g h j : Header P) :
    update P (tag P s) false (some (g,encode P s.2 p)) (some (h,encode P s.2 (p+1)))
      (some (j,encode P s.2 (p+2))) = (.inr (tag P s),encode P (P.next s).2 (p+1)) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [update,tag,encode,Net.next,bits,Option.map_some,Option.getD_some,decide_eq_true_eq]
  cases (P.command s.1 (zeros s.2)).2 i <;> simp [shift,Op.eval,encode]

private theorem first (w : Word Bool) (p : ℕ) :
    (p < w.idxOf true → w[p]? = some false) ∧
    (p = w.idxOf true → w[p]? ≠ some false) := by
  induction w generalizing p with
  | nil => simp
  | cons a w ih =>
    cases a <;> cases p <;> simp
    exact ih _

private theorem loading (w : Word Bool) (p : ℕ) :
    load P w[p]? (decide (p=0)) (decide (w.idxOf true < p)) =
      (.inl (decide (w.idxOf true ≤ p)),encode P (P.initial (fun _ => w.idxOf true)).2 p) := by
  have before := (first w p).1
  have at' := (first w p).2
  refine Prod.ext ?_ ?_
  · simp [load]; grind
  · funext i
    apply Bool.eq_iff_iff.mpr
    simp only [load,encode,Net.initial,decide_eq_true_eq]
    cases P.load i <;> simp <;> grind

private def run (w : Word Bool) (k : ℕ) := P.next^[k] (P.initial (fun _ => w.idxOf true))

private def header (w : Word Bool) (p : ℕ) : ℕ → Header P
  | 0 => .inl (decide (w.idxOf true ≤ p))
  | k+1 => .inr (tag P (run P w k))

private theorem header_pc (w : Word Bool) (p k : ℕ) :
    control P (header P w p k) = (run P w k).1 := by
  cases k with
  | zero => rfl
  | succ k => simp only [run,Function.iterate_succ_apply']; rfl

private theorem round {w : Word Bool} (hw : w ≠ []) (k p : ℕ) :
    pulse P w (p+1+2*k) p =
      some (header P w p k,encode P (run P w k).2 p) := by
  induction k generalizing p with
  | zero =>
    induction p with
    | zero =>
      rw [origin P hw 0]
      exact congrArg some (loading P w 0)
    | succ p ih =>
      rw [right,ih]
      change some (load P w[p+1]? false (decide (w.idxOf true ≤ p))) = _
      have e := loading P w (p+1)
      simp only [Nat.succ_ne_zero,decide_false,Nat.lt_succ_iff] at e
      exact congrArg some e
  | succ k ih =>
    have eq : run P w (k+1) = P.next (run P w k) := Function.iterate_succ_apply' ..
    induction p with
    | zero =>
      rw [show 0+1+2*(k+1) = 1+1+2*k+1 by omega,origin P hw,
        show 1+1+2*k-1 = 0+1+2*k by omega,ih,ih]
      simp only [source,show ¬1+1+2*k=0 by omega,decide_false,Bool.false_eq_true,ite_false,
        Option.map_some,header_pc,eq]
      exact congrArg some (at_root P (run P w k) _ _)
    | succ p ip =>
      rw [show p+1+1+2*(k+1) = p+1+2*(k+1)+1 by omega,right,ip,
        show p+1+2*(k+1)-2 = p+1+2*k by omega,ih,
        show p+1+2*(k+1)-1 = p+1+1+2*k by omega,ih,
        show p+1+2*(k+1) = p+2+1+2*k by omega,ih]
      simp only [header,relay,Option.map_some,eq]
      exact congrArg some (away P (run P w k) p _ _ _)

private theorem early (w : Word Bool) {t p : ℕ} (h : t ≤ p) : pulse P w t p = none := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    obtain _|p := p
    · omega
    rw [right,ih (by omega)]
    rfl

private theorem idle {w : Word Bool} (hw : w ≠ []) (k p : ℕ) :
    pulse P w (p+2+2*k) p = none := by
  induction p with
  | zero =>
    induction k with
    | zero =>
      rw [origin P hw 1]
      rfl
    | succ k ih =>
      rw [show 0+2+2*(k+1) = 3+2*k+1 by omega,origin P hw,
        show 3+2*k-1 = 0+2+2*k by omega,ih]
      simp [source]
  | succ p ih =>
    rw [show p+1+2+2*k = p+2+2*k+1 by omega,right,ih]
    rfl

/-- Exact spatial readout, including the ticks between consecutive commands.
It takes one tick to distinguish the origin from the input interior. -/
theorem readout {w : Word Bool} (hw : w ≠ []) (t p : ℕ) :
    (machine P).comp w t p = true ↔
      let s := P.next^[(t-(p+1))/2] (P.initial (fun _ => w.idxOf true))
      p < t ∧ P.done s.1 ∧ s.2 (P.out ()) = p := by
  change (result P (pulse P w t p) || result P (cell P w t p).prev) = true ↔ _
  rw [prev]
  by_cases h : t ≤ p
  · rw [early P w h,early P w (show t-1 ≤ p by omega)]
    simp [result,h.not_gt]
  let k := (t-(p+1))/2
  have e : t = p+1+2*k ∨ t = p+2+2*k := by unfold k; omega
  have target :
      (result P (pulse P w t p) || result P (pulse P w (t-1) p)) =
        result P (some (header P w p k,encode P (run P w k).2 p)) := by
    rcases e with e|e
    · have gap : pulse P w (t-1) p = none := by
        by_cases hk : k = 0
        · exact early P w (by omega)
        rw [show t-1 = p+2+2*(k-1) by omega,idle P hw]
      rw [gap,e,round P hw]
      exact Bool.or_false _
    · rw [show t-1 = p+1+2*k by omega,e,idle P hw,round P hw]
      exact Bool.false_or _
  rw [target]
  simp only [result,Option.any_some,header_pc,encode,Bool.and_eq_true,decide_eq_true_eq,
    Nat.lt_of_not_ge h,true_and]
  rfl

end CellularAutomata.Fuel.Skew
