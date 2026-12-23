import CellularAutomata.proofs.advice_theory.chunks.widths

/-!
# Printing a snapshot for every low address in the ledger

Each application uses a fixed observer alignment, mesh index, sign
and slot. The clocks and the high address lengths may vary freely.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Station Rectangle Script

variable {β I X : Type} [Alphabet β] {T : Reader (Label β) β} {D a : ℕ}

namespace Terminal

def head (r : Rectangle) : Word (Wire β) :=
  (r.header.drop (r.n-r.d) ++ List.replicate r.L (key .pass)).map bare

def script (β : Type) (a : ℕ) (r : Rectangle) :=
  seq (write (head r)) (Fan.tree (bare ∘ digit) a (r.k-r.G) (fun _ => panel r β))

def plan (T : Reader (Label β) β) (a : ℕ) (r : Rectangle) :=
  List.replicate (head (β := β) r).length Plate.pad ++
    Mount.layout Plate.pad a (r.k-r.G) (layout T r)

theorem depth_bound (β : Type) (a : ℕ) (r : Rectangle) :
    (script β a r).depth ≤ 2+a+1 :=
  max_le (Nat.zero_le _) (Fan.tree_depth _ _ _ _ (fun _ _ => depth r β))

omit [Alphabet β] in
theorem restore {r : Rectangle} (ok : r.Valid) :
    List.replicate (r.n-r.d) (bare (blank β)) ++ head r = (r.ask β).stem.map bare := by
  rw [head,← List.map_replicate,← List.map_append,← plain_header ok,← List.append_assoc,
    List.take_append_drop]
  simp only [ask,Rectangle.input,List.map_replicate]

end Terminal

set_option synthInstance.maxSize 4096

noncomputable local instance {σ E : Type} [Alphabet σ] [Alphabet E] :
    Alphabet (Plate.Site σ E) where
  inh := ⟨Plate.pad⟩
  dec := Classical.typeDecidableEq _
  fin := inferInstance

namespace Sheet

variable {J : ℕ → List X} {r : X → Rectangle} (h : Sheet J r T D a)

include h

theorem heads : Frames J fun x => Terminal.head (β := β) (r x) :=
  (h.header.append (h.L.fill (key .pass))).map bare

theorem clocks : Meter (groups J r) fun i => (r i.1).clocks :=
  ((h.groupL.const 2).add h.groupL.log).add h.groupL

theorem panels : Printed (groups J r) fun i => Terminal.panel (r i.1) β := by
  have lines := Printed.stationRows (β := β) (r := fun i : X × Word Bool => r i.1)
    (fun i => h.valid i.1) h.groupG h.groupL h.groupPower h.stations
  have divs := h.clocks.fill (none : Wire β)
  exact (Printed.write divs).seq
    ((Printed.probe divs).seq (lines.seq (Printed.write (divs.const [none]))))

theorem scripts : Printed J fun x => Terminal.script β a (r x) :=
  (Printed.write h.heads).seq (Printed.tree (g := fun x _ => Terminal.panel (r x) β)
    _ _ h.bits h.count h.fan h.panels)

theorem states : Frames J fun x => Terminal.plan T a (r x) := by
  classical
  have tags := Frames.stationTags (r := fun i : X × Word Bool => r i.1) (fun i => h.valid i.1)
    h.groupG h.groupL h.groupPower h.stations
  have line : Frames (groups J r) fun i => Terminal.layout T (r i.1) :=
    (h.clocks.fill Plate.pad).append ((tags.const [(.inl Refresh.initial : Plate.Site T.Slot (Bool × β))]).append
      ((tags.map (Plate.empty (σ := T.Slot) (E := Bool × β))).append (tags.const [Plate.pad])))
  exact (h.heads.replicate Plate.pad).append (Mount.printed (q := fun x => Terminal.layout T (r x))
    Plate.pad a h.bits h.count h.fan line)

theorem run (w : Fin 12) (j : ℕ) (s : Bool) (i : T.Slot) (x : X) (b : ℕ)
    (le : (r x).n ≤ 4*b) :
    Mount.Runs (Terminal.pipeline T w D j) (Terminal.start T w D)
      (Plate.machine (Terminal.timer T w D) (Terminal.files T w D) s i) ((4*(j+2)+1)*(b+1))
      (Terminal.script β a (r x)) (List.replicate ((r x).n-(r x).d) (bare (blank β)))
      (Terminal.plan T a (r x))
      ((Fan.names (lowBits r x)).flatMap fun u => Terminal.reading T w D j (r x) u s i) := by
  have idle := Plate.idle (Terminal.timer T w D) (Terminal.files T w D) s i none
  apply Mount.write_first _ _ _ _ _ (fun n => idle n _)
  rw [Terminal.restore (h.valid x)]
  apply Mount.run _ _ _ _ _ (fun n => idle n _)
  intro u hu
  have eq : ((r x).ask β).stem.map bare ++ u.map (bare ∘ digit) =
      ((r x).stemWord (β := β) u).map bare := by rw [stemWord,List.map_append,List.map_map]
  rw [eq]
  exact Terminal.run T w D j (h.valid x) hu (h.power x) s i (h.enough x) (h.deadline x j b le)

end Sheet

variable {P : ℕ → Prop} [DecidablePred P] [Alphabet I] {e : Edges I β}
    {r : Subtype P → Rectangle}

structure Assigned (e : Edges I β) (r : Subtype P → Rectangle) : Prop where
  selected : Selected P
  ledger : e.Ledger
  date : ∀ t, (r t).n = t.val+1
  size : ∀ t, (r t).d = e.lengths (t.val+1)

namespace Assigned

omit [Alphabet β] in
theorem origin {A : Type} (jobs : Assigned e r) (a : A) (t : Subtype P) :
    Unary.base a e t.val = List.replicate ((r t).n-(r t).d) a := by
  have len := jobs.ledger.valid.length (t.val+1) (Nat.succ_pos _)
  rw [Edges.answer,List.length_append] at len
  rw [Unary.base,jobs.date,jobs.size,Edges.lengths]
  congr 1
  omega

theorem snapshots (jobs : Assigned e r) (h : Sheet (Unary.jobs P) r T D a)
    (w : Fin 12) (j : ℕ) (s : Bool) (i : T.Slot) :
    Printable fun b => (groups (Unary.jobs P) r b).flatMap fun y =>
      Terminal.reading T w D j (r y.1) y.2 s i := by
  classical
  have collect := jobs.selected.panels jobs.ledger (bare (blank β)) (2+a+1) h.scripts
    (fun _ => Terminal.depth_bound ..) (Terminal.pipeline T w D j) (Terminal.start T w D)
    (Terminal.signal T w D) (Plate.machine (Terminal.timer T w D) (Terminal.files T w D) s i)
    h.states (out := fun t => (Fan.names (lowBits r t)).flatMap fun u =>
      Terminal.reading T w D j (r t) u s i) (4*(j+2)+1) Plate.pad (Plate.idle _ _ _ _ none) (by
      intro b t ht
      rw [jobs.origin]
      exact h.run w j s i t b (by rwa [jobs.date]))
  refine collect.congr fun b => ?_
  simp only [groups,rows,branches,List.flatMap_assoc,List.flatMap_map]

end Assigned
end CellularAutomata.Advice.Unary
