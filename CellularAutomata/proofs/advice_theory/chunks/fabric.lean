import CellularAutomata.proofs.advice_theory.chunks.taps

/-!
# Running the query pipeline and its receivers together

The old left neighbour supplies the local computation; the new one
supplies the row of every open query as well as the panel bus.
Outside the finite layout the panel state is absent at all times.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

namespace Panel

variable {α I S X Y Q O : Type} [Alphabet I] [Alphabet Y]
    (P : Pipe α S X) (d : Trace X) (M : Panel (Option X) Y Q O)

private abbrev Cell (α I S X Y Q : Type) :=
  Pipe.Op α I × Pipe.Site S X I × Y × Option Q

private def drive : Diagonal.Rule (Cell α I S X Y Q) X :=
  fun left c r =>
    let l := left.elim (fun _ => none) fun pair => pair.1.2.2.2
    let input := left.elim (fun x => some (fun _ => x)) fun pair => pair.2.2.1.2
    let y := left.elim (fun _ => default) fun pair => pair.2.2.2.1
    let next := P.step c.1 input c.2.1
    (c.1,next,c.2.2.2.elim (default,none) fun q =>
      let a := M.step (Taps.read c.1 next) y l q r.2.2.2
      (a.2,some a.1))

private def wire (f : ℕ → ℕ → Y) (w : ℕ → Word Q) : ℕ → ℕ → Y
  | 0,_ => default
  | t+1,i => if i < (w t).length then f t (i+1) else default

private def sheet (ops : Word (Pipe.Op α I)) (w : ℕ → Word Q) (f : ℕ → ℕ → Y)
    (t i : ℕ) : Cell α I S X Y Q :=
  (Taps.code ops i,Taps.state P d ops t i,wire f w t i,(w t)[i]?)

private theorem advance (ops : Word (Pipe.Op α I)) (w : ℕ → Word Q) (f : ℕ → ℕ → Y)
    (zero : ∀ t, f t 0 = default)
    (next : ∀ t, M.Tick (Taps.showRow P d (Taps.record ops fun _ => []) t)
      (w t) (w (t+1)) (f t)) (t i : ℕ) :
    let u := sheet P d ops w f
    u (t+1) i = drive P M (if i = 0 then .inl (d t) else .inr (u t (i-1),u (t+1) (i-1)))
      (u t i) (u t (i+1)) := by
  let u := sheet P d ops w f
  let a : X ⊕ (Cell α I S X Y Q × Cell α I S X Y Q) :=
    if i = 0 then .inl (d t) else .inr (u t (i-1),u (t+1) (i-1))
  have pipe : P.step (u t i).1
      (a.elim (fun x => some (fun _ => x)) fun pair => pair.2.2.1.2) (u t i).2.1 =
      Taps.state P d ops (t+1) i := by
    cases i with
    | zero => simp [a,u,sheet,Taps.state,Pipe.line]
    | succ i =>
      simp only [a,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Sum.elim_inr,u,sheet,Taps.state,
        ← Nat.add_assoc,Pipe.line]
      rw [← Nat.add_right_comm i 1 t]
      rfl
  have curr := (next t).old
  have later := (next t).new
  change u (t+1) i = drive P M a (u t i) (u t (i+1))
  unfold drive
  dsimp only
  rw [pipe]
  by_cases inside : i < (Taps.showRow P d (Taps.record ops fun _ => []) t).length
  · have hi : i < (w t).length := by omega
    have hj : i < (w (t+1)).length := by omega
    have send : (a.elim (fun _ => default) fun pair => pair.2.2.2.1) = f t i := by
      cases i with
      | zero => exact (zero _).symm
      | succ i => simp [a,u,sheet,wire,show i < (w t).length by omega]
    have step := (next t).here i inside
      (a.elim (fun _ => none) fun pair => pair.1.2.2.2) (w t)[i+1]?
      (fun pos => by simp [a,pos.ne',u,sheet]) (fun _ => rfl)
    rw [send]
    simp only [u,sheet,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      Option.elim_some,wire,ite_eq_left hi,Taps.received P d ops t i inside,step]
  simp only [u,sheet,wire,ite_eq_right (by omega : ¬i < (w t).length),
    List.getElem?_eq_none (by omega : (w t).length ≤ i),
    List.getElem?_eq_none (by omega : (w (t+1)).length ≤ i),Option.elim_none]

variable [Alphabet α] [Alphabet S] [Alphabet X] [Alphabet Q] [Alphabet O]

theorem execute (sig : Signal d) {ops : ℕ → Word (Pipe.Op α I)} {q : ℕ → Word Q}
    {out : ℕ → Word O} (input : Printable ops) (initial : Printable q) (k : ℕ)
    (h : ∀ b, M.Runs (Taps.showRow P d (Taps.record (ops b) fun _ => []))
      (q b) (k*(b+1)) (out b)) : Printable out := by
  choose w f init zero next result stable using fun b => h b (fun _ => default)
  let u (b) := sheet P d (ops b) (w b) (f b)
  have start : Built fun b => u b 0 := by
    refine ((From.pair input initial).map fun p =>
      (p.1.getD (.copy default default),P.idle,(default : Y),p.2)).congr ?_
    intro b i
    simp only [u,sheet,init,Taps.initial,Taps.code,wire,tape]
  have step : Diagonal.Advances (drive P M) d u := by
    constructor
    · exact fun b t => advance P d M (ops b) (w b) (f b) (zero b) (next b) t 0
    intro b t i
    simpa only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using
      advance P d M (ops b) (w b) (f b) (zero b) (next b) t (i+1)
  obtain ⟨c,small⟩ := input.short
  have done : Printable fun b => (w b (k*(b+1))).map M.read := by
    refine Diagonal.build sig start step (fun z => z.2.2.2.map M.read) (2*k+c) ?_
    intro b t i le
    change (w b t)[i]?.map M.read = _
    rw [← List.getElem?_map]
    by_cases past : k*(b+1) ≤ t
    · rw [stable b t past]; rfl
    have len (j) : (w b j).length ≤ c*(b+1) := by
      rw [(next b j).old,Taps.showRow,List.length_map,Taps.size]
      exact small b
    rw [Nat.add_mul,Nat.mul_assoc] at le
    rw [tape,List.getElem?_eq_none (by rw [List.length_map];have := len t;omega),
      List.getElem?_eq_none (by rw [List.length_map];have := len (k*(b+1));omega)]
  exact (done.filterMap id).congr fun b => by rw [List.filterMap_map]; exact result b

end Panel
end CellularAutomata.Advice.Unary
