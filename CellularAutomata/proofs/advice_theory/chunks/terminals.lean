import CellularAutomata.proofs.advice_theory.chunks.footprints
import CellularAutomata.proofs.advice_theory.chunks.plate_run
import CellularAutomata.proofs.advice_theory.chunks.station_layout

/-!
# Connecting each receiver to its own spelling

The clock tap is on the parent track, after the dividers but before
the forks. The final column is a guard. Between them the instruction
positions agree exactly with the roles on the receiver tape.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Station

namespace Plate

open Cursor

variable {X Y σ E : Type} {G b : ℕ}

def taps (b : ℕ) (off : X) (atSite : Word Bool → Fin G → X) :=
  (Fan.prefixes G).flatMap fun v => row v off off (atSite v) (fun _ : Fin b => off)

theorem taps_map (f : X → Y) (off : X) (atSite : Word Bool → Fin G → X) :
    (taps b off atSite).map f = taps b (f off) (fun v j => f (atSite v j)) := by
  simp only [taps,List.map_flatMap,row_map]

theorem taps_length (off : X) (atSite : Word Bool → Fin G → X) :
    (taps b off atSite).length = span G b := by
  simp only [taps,List.length_flatMap,row_size,span]

theorem ink_taps (file : X → Files σ E) (off : X) (atSite : Word Bool → Fin G → X) :
    ((marks G b).zip (taps b off atSite)).map (fun z => ink z.1 (file z.2)) =
      tags G b (fun v s i j => file (atSite v j) s i) := by
  let pairs := (Fan.prefixes G).flatMap fun v =>
    row v ((.gap : Mark),off) (.entry,off)
      (fun j => (site v G (fun _ _ _ _ => none) j,atSite v j))
      (fun j : Fin b => (.data (decide (G+j.val = 0)),off))
  have eq : (marks G b).zip (taps b off atSite) = pairs := by
    symm
    apply List.zip_of_prod
    · simp only [pairs,marks,tags,Cursor.tape,image,List.map_flatMap,row_map]
    simp only [pairs,taps,List.map_flatMap,row_map]
  rw [eq]
  simp only [pairs,tags,Cursor.tape,image,List.map_flatMap,row_map,site,ink]

theorem connected (file : X → Files σ E) (off : X) (B : ℕ)
    (atSite : ℕ → Word Bool → Fin G → X) :
    Fits file b (fun k v s i j => file (atSite ((k+1)*B) v j) s i) B
      (fun t => taps b off (atSite t)) := by
  refine ⟨fun _ => taps_length ..,?_⟩
  intro t h
  have ht := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)
  have live : 0 < t/B := Nat.pos_of_ne_zero fun eq => by
    rw [eq,zero_mul] at ht
    exact h.1.ne ht
  simp only [ink_taps,Nat.sub_add_cancel live,ht]

end Plate

namespace Terminal

open Rectangle Script

variable {β : Type} (r : Rectangle) (u : Word Bool)

def panel (β : Type) :=
  seq (write (List.replicate r.clocks none))
    (seq probe (seq (each (Fan.prefixes r.G) (Extract.row r β)) (write [none])))

theorem depth (β : Type) : (panel r β).depth ≤ 2 := by
  refine max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (max_le
    (depth_each fun _ _ => ?_) (Nat.zero_le _)))
  exact max_le (depth_each fun _ _ => le_rfl) (Nat.zero_le _)

def clockWord : Word (Wire β) := (r.stemWord u).map bare ++ List.replicate r.clocks none

def terminal (v : Word Bool) (j : Fin r.G) : Word (Wire β) :=
  clockWord r u ++ (marked (v.map digit) r.G r.G (hot j)).map some

theorem wiring :
    footprint (panel r β) ((r.stemWord u).map bare) =
      List.replicate r.clocks none ++ some (clockWord r u) ::
        (Plate.taps r.L none (fun v j => some (terminal r u v j)) ++ [none]) := by
  have one (v : Word Bool) :
      none :: footprint (Extract.row r β v) (clockWord r u) =
        Cursor.row v none none (fun j => some (terminal r u v j)) (fun _ : Fin r.L => none) := by
    simp only [Extract.row,footprint,footprint_each,call,visit,List.length_replicate,
      List.length_map,marked_length,Cursor.row,terminal,List.replicate_succ,List.cons_append,
      List.ofFn_eq_map,List.map_const',List.length_finRange]
  unfold clockWord at one
  simp only [panel,footprint,visit,List.length_replicate,footprint_each,one,Plate.taps]
  rfl

variable {r u}

theorem terminal_eq (ok : r.Valid) (bits : u.length = r.k-r.G) (v : Word Bool) (j : Fin r.G) :
    terminal (β := β) r u v j =
      program (r.stemWord u ++ v.map digit) r.n r.G r.clocks (hot j) :=
  (splice _ _ _ _ _ _ (Extract.stem_size_group ok bits β)).symm

theorem clock_eq (ok : r.Valid) (bits : u.length = r.k-r.G) :
    clockWord (β := β) r u =
      program (r.stemWord u) r.n r.G r.clocks (fun _ => false) := by
  simpa [clockWord,marked] using
    (splice [] _ _ _ (fun _ => false) _ (Extract.stem_size_group ok bits β)).symm

end Terminal
end CellularAutomata.Advice.Unary
