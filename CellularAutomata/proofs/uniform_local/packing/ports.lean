import CellularAutomata.proofs.uniform_local.packing.screen
import CellularAutomata.proofs.uniform_local.packing.wiring

/-!
# Spaced input at the physical terminals

Use any occurrence of a tap in the compiled script. The two copies
may be far apart in space: they see the same logical row at their
respective skew times. A dead row cannot generate a full proposal.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Rectangle.Extract

open Station

variable {β : Type} [Alphabet β] (r : Rectangle) (p : Script (Wire β)) (m : ℕ)
    (T : Reader (Label β) β) (z : Fin 12) (u : Word Bool)

abbrev Ports (G m : ℕ) := Word Bool → Fin G → ℕ × Fin (m+1)

def Linked (f : Ports r.G m) :=
  ∀ v, v.length ≤ r.G → ∀ j, Script.Connected (p.install m) p.size (f v j)
    (program (r.stemWord u ++ v.map digit) r.n r.G r.clocks (hot j))

theorem connected {a : ℕ} (ok : r.Valid) (bits : u.length = r.k-r.G)
    (sub : ∀ w ∈ ((script r β a).visit (List.replicate (r.n-r.d) (bare (blank β)))).2,
      w ∈ (p.visit []).2) (fits : p.depth ≤ m) : ∃ f, Linked r p m u f := by
  refine ⟨fun v j => p.pin m (program (r.stemWord u ++ v.map digit) r.n r.G r.clocks (hot j)),
    fun _ short j => p.pinned fits (sub _ (visit ok a bits short j))⟩

variable (f : Ports r.G m)

def arrival (v : Word Bool) (j : Fin r.G) (t : ℕ) :=
  let C := (reader (β := β) (r.lane z)).ca
  let q := f v j
  let clock := q.1 + Cursor.stride*t + 1
  let site := (processor C T).pipe.timed.spaced (Column.empty (fun _ => true))
    (p.install m) Cursor.stride clock q.1
  site.2.map fun x => x q.2

def stream : Feed r.G T.Slot (Bool × β) :=
  fun k v sign i j => (arrival r p m T z f v j ((k+1)*epoch r.L)).bind fun bus =>
    Station.read (reader (r.lane z)).ca T sign i bus.2.1

variable {r p m u f} (link : Linked r p m u f) (power : 2^r.clocks = epoch r.L)
    {v : Word Bool} (short : v.length ≤ r.G)

include link power short

theorem arriving (j : Fin r.G) (t : ℕ) :
    let C := (reader (β := β) (r.lane z)).ca
    let x := r.stemWord u ++ v.map digit
    arrival r p m T z f v j t =
      some ((processor C T).pipe.scan (Column.empty (pulse (epoch r.L)))
        (marked x r.n r.G (hot j)) t) := by
  obtain ⟨a,i,e,_,load,op,eq⟩ := link v short j
  simp only [arrival,e,Pipe.spaced_eq _ _ _ (by decide : 0 < Cursor.stride),
    Pipe.output _ _ _ load _ op,Option.map_some,eq,clocked,power]

theorem control (j : Fin r.G) (t : ℕ) :
    (arrival r p m T z f v j t).map Prod.fst = some (pulse (epoch r.L) t) ∧
      (arrival r p m T z f v j t).isSome := by
  have pos : 0 < epoch r.L := by rw [← power]; positivity
  rw [arriving T z link power short]
  exact ⟨congrArg some (Station.flags _ _ _ _ _ _ _ pos t).1,rfl⟩

theorem off {k : ℕ}
    (ended : (r.stemWord (β := β) u).length+v.length ≤ (k+1)*epoch r.L) (sign i) :
    page r.L (stream r p m T z f) (k+1) v sign i = [] := by
  have pos : 0 < epoch r.L := by rw [← power]; positivity
  have empty : stream r p m T z f k v sign i = fun _ => none := by
    funext j
    rw [stream,arriving T z link power short]
    let C := (reader (β := β) (r.lane z)).ca
    have last := (Station.flags C T (r.stemWord u ++ v.map digit) r.n r.G _ (hot j)
      pos ((k+1)*epoch r.L)).2
    have no := mt last.mp (by simpa using not_lt.mpr ended)
    rw [Option.bind_some,Option.not_isSome_iff_eq_none.mp no]
    rfl
  simp [page,empty,decode]

omit short in
theorem feeds :
    Delivers (reader (r.lane z)).ca T (r.stemWord u) digit r.n r.G (epoch r.L)
      (stream r p m T z f) := by
  intro k v hv live sign i j
  rw [stream,arriving T z link power hv,Option.bind_some]
  exact completed _ _ _ _ _ _ _ (by rw [← power]; positivity) _ (by simpa) _ _

end CellularAutomata.UniformLocal.Pace.Packing.Rectangle.Extract
