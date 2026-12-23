import CellularAutomata.proofs.advice_theory.chunks.terminals
import CellularAutomata.proofs.advice_theory.chunks.mesh

/-!
# Actual snapshots in a group

Here the mesh period is computed from the number of letters through
the low address. Thus the sampling band parameter is `n-G`, and
different jobs may share all their initial columns.
-/

namespace CellularAutomata.Advice.Unary.Terminal

open UniformLocal.Pace.Packing Station Rectangle

variable {β : Type} [Alphabet β] (T : Reader (Label β) β) (w : Fin 12)
    (D j : ℕ) (r : Rectangle) (u : Word Bool)

abbrev Bus := Column.Bus Bool (Data (reader w).ca T) × Mesh.Bus (scale D)

def pipeline := Mesh.pair (processor (reader w).ca T).pipe.timed (Mesh.shift (scale D) j)

def start : Trace (Bus T w D) := fun t => (Column.empty (fun _ => true) t,Mesh.start (scale D) t)

theorem signal : Signal (start T w D) := Mesh.starts _ _

private theorem parallel (x : Word (Wire β)) :
    (pipeline T w D j).scan (start T w D) x = fun t =>
      ((processor (reader w).ca T).pipe.timed.scan (Column.empty (fun _ => true)) x t,
        (Mesh.shift (scale D) j).scan (Mesh.start (scale D)) x t) :=
  Mesh.parallel _ _ _ _ _

def timer (x : Option (Bus T w D)) : Bool × Bool :=
  x.elim (false,false) fun z => (z.1.1,z.2.2)

def files (x : Option (Bus T w D)) : Cursor.Files T.Slot (Bool × β) :=
  fun s i => x.bind fun z => Station.read (reader w).ca T s i z.1.2.1

def input : Feed r.G T.Slot (Bool × β) :=
  fun k v s i a =>
    let z := (processor (reader w).ca T).pipe.scan (Column.empty (pulse (epoch r.L)))
      (marked (r.stemWord u ++ v.map digit) r.n r.G (hot a)) ((k+1)*epoch r.L)
    Station.read (reader w).ca T s i z.2.1

def meshTime := j*((r.n-r.G)/scale D)

def layout :=
  List.replicate r.clocks Plate.pad ++ Plate.layout T.Slot (Bool × β) r.G r.L

def reading (s : Bool) (i : T.Slot) :=
  Plate.result s i r.G r.L (page r.L (input T w r u)
    (boundary D (r.n-r.G) (epoch r.L) j))

variable {r u} (ok : r.Valid) (bits : u.length = r.k-r.G)
    (pow : 2^r.clocks = epoch r.L)

include ok bits pow

private theorem clock (t : ℕ) :
    timer T w D (some ((pipeline T w D j).scan (start T w D) (clockWord r u) t)) =
      (pulse (epoch r.L) t,decide (t = meshTime D j r)) := by
  have size := Extract.stem_size_group ok bits β
  have gap : 0 < scale D := by unfold scale; omega
  have eq : clockWord (β := β) r u =
      ((r.stemWord u).map fun x => (x,none)).map some ++ List.replicate r.clocks none := by
    rw [List.map_map]; rfl
  simp only [timer,parallel,Option.elim_some,Prod.mk.injEq]
  constructor
  · rw [clock_eq ok bits,clocked,pow]
    exact (flags _ _ _ _ _ _ _ (by rw [← pow]; positivity) _).1
  rw [eq,Mesh.after _ gap,List.length_map,show (r.stemWord (β := β) u).length = r.n-r.G by omega]
  rfl

private theorem sites :
    Plate.Fits (files T w D) r.L (input T w r u) (epoch r.L) (fun t =>
      Plate.taps r.L none fun v a =>
        some ((pipeline T w D j).scan (start T w D) (terminal r u v a) t)) := by
  let site := fun t v a => some ((pipeline T w D j).scan (start T w D) (terminal r u v a) t)
  have feeds : (fun k v s i a => files T w D (site ((k+1)*epoch r.L) v a) s i) =
      input T w r u := by
    funext k v s i a
    simp only [files,site,parallel,terminal_eq ok bits,clocked,pow,
      Option.bind_some,input]
  rw [← feeds]
  exact Plate.connected _ _ _ site

theorem run (s : Bool) (i : T.Slot) (enough : Cursor.work r.G r.L < epoch r.L)
    {N : ℕ} (past : Refresh.date (epoch r.L) (meshTime D j r) < N) :
    (Plate.machine (timer T w D) (files T w D) s i).Runs
      (Taps.showRow (pipeline T w D j) (start T w D)
        (footprint (panel r β) ((r.stemWord u).map bare)))
      (layout T r) N (reading T w D j r u s i) := by
  have pos : 0 < epoch r.L := by rw [← pow]; positivity
  have go := Plate.runs (timer T w D) (files T w D) s i _ _ _ pos enough
    (sites T w D j ok bits pow) (clock T w D j ok bits pow) none past
  have first := Plate.idle (timer T w D) (files T w D) s i none r.clocks N
  rw [wiring]
  unfold Taps.showRow
  simpa only [List.map_append,List.map_replicate,List.map_cons,List.map_nil,
    Option.map_none,Option.map_some,Plate.taps_map,layout,List.nil_append,
    reading,boundary,meshTime] using first.append go

omit ok bits in
theorem delivers :
    Delivers (reader w).ca T (r.stemWord u) digit r.n r.G (epoch r.L) (input T w r u) := by
  intro k v _ live s i a
  exact completed _ _ _ _ _ _ _ (by rw [← pow]; positivity) _ (by simpa) _ _

end CellularAutomata.Advice.Unary.Terminal
