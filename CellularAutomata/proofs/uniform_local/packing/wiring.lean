import CellularAutomata.proofs.uniform_local.packing.extraction

/-!
# Feeding actual packet reports from the extraction line

The tap assignment is fixed before choosing the observer, the epoch
or the slot. A station reads only the skewed rows at its own taps.
The rolling-page recurrence uses no operations on symbolic terms.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Rectangle

open Station

variable {β : Type} [Alphabet β] (r : Rectangle)

namespace Extract

variable (p : Script (Wire β)) (m t : ℕ) (T : Reader (Label β) β) (z : Fin 12)

def signals (u : Word Bool) : Feed r.G T.Slot (Bool × β) :=
  fun b v sign i j =>
    let w := program (r.stemWord u ++ v.map digit) r.n r.G r.clocks (hot j)
    let point := p.pin m w
    let time := point.1+(b+1)*epoch r.L+1
    let C := (reader (β := β) (r.lane z)).ca
    if time ≤ t then
      let bus := (processor C T).pipe.timed.line (Column.empty (fun _ => true))
        (p.install m) time point.1
      bus.2.bind fun row => Station.read C T sign i (row point.2).2.1
    else none

def sample (D H : ℕ) (c : Ticket T D) :=
  let bits := r.code c.1
  let u := bits.take (r.k-r.G)
  let v := bits.drop (r.k-r.G)
  let k := boundary D H (epoch r.L) c.2.1.val
  let buf := page r.L (signals r p m t T z u) k v c.2.2.1 c.2.2.2
  (u ++ (buf.take r.G).map Prod.fst,buf.map Prod.snd)

def samples (D H : ℕ) :=
  (r.tickets T D H (epoch r.L)).image (sample r p m t T z D H)

variable {r p m t} {a : ℕ} (ok : r.Valid) (power : 2^r.clocks = epoch r.L)
    (sub : ∀ w ∈ ((script r β a).visit (List.replicate (r.n-r.d) (bare (blank β)))).2,
      w ∈ (p.visit []).2)
    (fits : p.depth ≤ m) (time : p.size+r.n ≤ t)

include ok power sub fits time in
theorem feed {u : Word Bool} (bits : u.length = r.k-r.G) :
    Delivers (reader (r.lane z)).ca T (r.stemWord u) digit r.n r.G (epoch r.L)
      (signals r p m t T z u) := by
  intro k v short live sign i j
  obtain ⟨b,s,atSite,inside,load,here,addr⟩ :=
    p.pinned fits (sub _ (visit ok a bits short j))
  have eq := Station.output (reader (r.lane z)).ca T _ _ _ _ _ (p.install m) load _ here s addr k
    (by simpa [power] using live) sign i
  rw [power] at eq
  have := stem_size_group ok bits β
  have seen : b.length+(k+1)*epoch r.L+1 ≤ t := by omega
  simp only [signals,atSite,ite_eq_left seen]
  exact eq

variable {T} {H D : ℕ}

theorem station_code (x : Word (Label β)) (mem : x ∈ r.stations β) :
    (r.code x).length ≤ r.k ∧ r.raw (r.code x) = x := by
  obtain ⟨l,hl,atL⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨ds,_,rfl⟩ := Finset.mem_image.mp atL
  have eq : address (r.ask β).stem (r.ask β).bit ds = r.raw (List.ofFn ds) := by
    simp [address,raw_eq,ask,List.map_ofFn,Function.comp_def]
  rw [eq,raw_code,List.length_ofFn]
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hl),rfl⟩

include ok power sub fits time

theorem report_eq (c : Ticket T D) (ticket : c ∈ r.tickets T D H (epoch r.L)) :
    sample r p m t T z D H c = r.report T D H (epoch r.L) z c := by
  obtain ⟨mem,late,beforeEnd⟩ := Finset.mem_filter.mp ticket
  obtain ⟨short,eq⟩ := station_code c.1 (Finset.mem_product.mp mem).1
  have len : c.1.length = (r.ask β).stem.length+(r.code c.1).length := by
    calc
      _ = (r.raw (β := β) (r.code c.1)).length := congrArg List.length eq.symm
      _ = _ := by rw [raw_eq,List.length_append,List.length_map]
  let u := (r.code c.1).take (r.k-r.G)
  let v := (r.code c.1).drop (r.k-r.G)
  have bits : u.length = r.k-r.G := by
    have := stem_size ok β
    rw [List.length_take]; omega
  have last : v.length ≤ r.G := by rw [List.length_drop]; omega
  have name : r.stemWord u ++ v.map digit = c.1 := by
    rw [stemWord,List.append_assoc,← List.map_append,List.take_append_drop]
    exact (raw_eq r (r.code c.1)).symm.trans eq
  let k := boundary D H (epoch r.L) c.2.1.val
  have live : k*epoch r.L < (r.stemWord (β := β) u).length+v.length := by
    have h := congrArg List.length name
    rw [List.length_append,List.length_map] at h
    exact beforeEnd.trans_eq h.symm
  have buf := delivers _ (stem_size_group ok bits β) (feed T z ok power sub fits time bits)
    r.L k v last live c.2.2.1 c.2.2.2
  dsimp only at buf
  rw [name,side,show (c.1.length:ℤ)-1-↑(k*epoch r.L) = ↑(c.1.length-(k*epoch r.L+1))
    by unfold k; omega] at buf
  unfold sample report
  dsimp only
  rw [buf]

theorem reports (D H : ℕ) :
    samples r p m t T z D H = r.pool T D H (epoch r.L) z :=
  Finset.image_congr (report_eq z ok power sub fits time)

end Extract
end CellularAutomata.UniformLocal.Pace.Packing.Rectangle
