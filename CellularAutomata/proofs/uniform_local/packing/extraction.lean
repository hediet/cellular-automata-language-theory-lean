import CellularAutomata.proofs.uniform_local.packing.pages
import CellularAutomata.proofs.uniform_local.packing.trunk

/-!
# Physical layout of one extraction slice

The divider chain is paid once per group. Inside that group print
one short branch per prefix, with one copy per possible origin depth
and a page of `L` scratch sites. A copy never prints the large common
prefix. The logical input at its tap includes that prefix.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Rectangle

open Script Station

variable {β : Type} (r : Rectangle)

def digit (b : Bool) : Label β := key (.bit b)

def stemWord (u : Word Bool) := (r.ask β).stem ++ u.map digit

def clocks := 2+Nat.log 2 r.L+r.L

theorem clocks_eq {l : ℕ} (pow : r.L = 2^l) : 2^r.clocks = epoch r.L := by
  rw [clocks,pow,Nat.log_pow (by decide : 1 < 2),epoch_power]

abbrev Wire (β : Type) := Option (Mark (Label β))

namespace Extract

def row (β : Type) (v : Word Bool) : Script (Wire β) :=
  seq (each (List.finRange r.G) fun j =>
      call ((marked (v.map digit) r.G r.G (hot j)).map some))
    (write (List.replicate r.L none))

def group (β : Type) :=
  seq (write (List.replicate r.clocks none)) (each (Fan.prefixes r.G) (row r β))

def script (β : Type) (a : ℕ) :=
  seq (write (((r.ask β).stem.drop (r.n-r.d)).map bare))
    (Fan.tree (bare ∘ digit) a (r.k-r.G) (fun _ => group r β))

theorem depth (β : Type) (a : ℕ) : (script r β a).depth ≤ 2+a+1 := by
  refine max_le (Nat.zero_le _) (Fan.tree_depth _ _ _ _ ?_)
  intro u _
  refine max_le (Nat.zero_le _) (depth_each fun v _ => ?_)
  exact max_le (depth_each fun _ _ => le_rfl) (Nat.zero_le _)

variable {r} (ok : r.Valid)

include ok

theorem price (β : Type) {v : Word Bool} (len : v.length ≤ r.G) :
    (row r β v).size+1 ≤ 4*(r.G*r.G+r.L) := by
  have one := Script.bounded (l := List.finRange r.G)
    (f := fun j => call ((marked (v.map (digit (β := β))) r.G r.G (hot j)).map some))
    (r.G+2) (by intro j _; simp;omega)
  rw [List.length_finRange,Nat.mul_add] at one
  have small := ok.group.2
  have pos := ok.live
  rw [row,Script.size,Script.size,List.length_replicate]
  omega

theorem group_size (β : Type) :
    (group r β).size ≤ 8*((2*2^r.G)*(r.G*r.G+r.L)) := by
  have pages := (Script.bounded (l := Fan.prefixes r.G) (f := row r β)
    (4*(r.G*r.G+r.L)) (fun _ mem => price ok β (Fan.mem_prefixes.mp mem))).trans
      (Nat.mul_le_mul_right _ (Fan.count_prefixes r.G))
  have space : r.L ≤ (2*2^r.G)*(r.G*r.G+r.L) :=
    (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have short : r.clocks ≤ 4*r.L := by
    have := Nat.log_le_self 2 r.L
    have := ok.live
    unfold clocks; omega
  rw [Nat.mul_left_comm _ 4] at pages
  rw [group,Script.size,Script.size,List.length_replicate]
  omega

theorem stem_size (β : Type) : (r.ask β).stem.length+r.k = r.n := by
  simp [ask,input,Nat.add_assoc,(dimensions ok).1]

theorem size (β : Type) (a : ℕ) : (script r β a).size ≤ 8*r.layout a := by
  have maxSize := Fan.cost (bare ∘ digit) a (r.k-r.G) (fun _ => group r β)
  rw [Finset.sum_const,smul_eq_mul,List.toFinset_card_of_nodup (Fan.unique _),Fan.length]
    at maxSize
  have paid := Nat.mul_le_mul_left (2^(r.k-r.G)) (group_size ok β)
  rw [Nat.mul_left_comm _ 8,← Nat.mul_assoc (2^(r.k-r.G))] at paid
  have head := stem_size ok β
  rw [script,Script.size,Script.size,List.length_map,List.length_drop,layout]
  omega

theorem stem_size_group {u : Word Bool} (bits : u.length = r.k-r.G) (β : Type) :
    (r.stemWord (β := β) u).length + r.G = r.n := by
  have := ok.group.1
  have := stem_size ok β
  rw [stemWord,List.length_append,List.length_map,bits]; omega

theorem visit (a : ℕ) {u v : Word Bool} (bits : u.length = r.k-r.G)
    (short : v.length ≤ r.G) (j : Fin r.G) :
    program (r.stemWord u ++ v.map digit) r.n r.G r.clocks (hot j) ∈
      ((script r β a).visit (List.replicate (r.n-r.d) (bare (blank β)))).2 := by
  have init : List.replicate (r.n-r.d) (bare (blank β)) ++
      ((r.ask β).stem.drop (r.n-r.d)).map bare = (r.ask β).stem.map bare := by
    have left := ok.left
    have right := ok.right
    have head : (r.ask β).stem.take (r.n-r.d) = List.replicate (r.n-r.d) (blank β) := by
      unfold ask input
      rw [List.take_append_of_le_length (by rw [header_length];omega),plain_header ok]
    have eq := congrArg (List.map bare) (List.take_append_drop (r.n-r.d) (r.ask β).stem)
    rwa [List.map_append,head,List.map_replicate] at eq
  simp only [script,Script.visit,Fan.tree_visit,init,List.nil_append]
  refine List.mem_flatMap.mpr ⟨u,Fan.mem.mpr bits,?_⟩
  simp only [group,Script.visit,visit_each,List.nil_append]
  refine List.mem_flatMap.mpr ⟨v,Fan.mem_prefixes.mpr short,?_⟩
  simp only [row,Script.visit,visit_each,List.append_nil]
  refine List.mem_flatMap.mpr ⟨j,List.mem_finRange _,?_⟩
  rw [splice _ _ _ _ _ _ (stem_size_group ok bits β),call_visit]
  simp only [stemWord,List.map_append,List.map_map,List.mem_singleton]

end Extract
end CellularAutomata.UniformLocal.Pace.Packing.Rectangle
