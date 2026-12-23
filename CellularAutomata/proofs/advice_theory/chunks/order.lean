import CellularAutomata.proofs.advice_theory.chunks.packets
import CellularAutomata.proofs.advice_theory.chunks.permutation

/-!
# From groups of packets to a contiguous strip

Reverse the address bits inside each packet first, then on the whole
lane. Each lane is now in increasing ordinal order. Interleaving the
twelve lanes gives decreasing positions starting just below `stop`.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Rectangle

variable {X β : Type} [Alphabet β] {J : ℕ → List X} {r : X → Rectangle}
    {T : Reader (Label β) β} {D a : ℕ}

private theorem concat_number (u v : Word Bool) :
    number (u ++ v) = number u + 2^u.length*number v := by
  induction u with
  | nil => simp [number]
  | cons d u ih => rw [List.cons_append,number,ih,number,List.length_cons,pow_succ]; ring

def laneData (A : Advice Unit β) (z : Fin 12) (s : Rectangle) :=
  (List.range s.width).map fun i => (s.value z (answer A s.n) i).2

theorem Sheet.ordered (h : Sheet J r T D a) {A : Advice Unit β} {z : Fin 12}
    (data : Frames (places J r) fun i => expected A (r i.1.1) z (i.1.2 ++ i.2)) :
    Frames J fun x => laneData A z (r x) := by
  let l (x : X) := Nat.log 2 (r x).L
  have pow (x) : 2^l x = (r x).L := by
    obtain ⟨j,_,_,eq⟩ := h.large x
    simp [l,eq,Nat.log_pow (by decide : 1 < 2)]
  let f (x : X) (j : ℕ) := ((r x).value z (answer A (r x).n) j).2
  let packet (i : (X × Word Bool) × Word Bool) (v : Word Bool) :=
    f i.1.1 (number (i.1.2 ++ i.2)+2^(r i.1.1).k*number v.reverse)
  have width : Meter (places J r) fun i => 2^l i.1.1 := by
    simpa only [pow,expected_length] using data.length
  have natural : Frames (places J r) fun i => (Fan.names (l i.1.1)).map (packet i) := by
    refine data.congr fun i => ?_
    rw [binary_names,List.map_map]
    simp only [expected,payload,List.map_map,Function.comp_def]
    rw [← pow i.1.1]
    apply List.map_congr_left
    intro j hj
    simp only [packet,List.reverse_reverse,number_digits (List.mem_range.mp hj),f]
  have sorted := Shuffle.permute (f := packet) width natural
  have joined := (sorted.join h.groupPower.branchCount).join h.count.branchCount
  let k (x) := (r x).k+l x
  have words : Frames J fun x => (Fan.names (k x)).map (fun u => f x (number u)) := by
    refine joined.congr fun x => ?_
    have names := Fan.parts (lowBits r x) (r x).G
    rw [lowBits,Nat.sub_add_cancel (h.valid x).group.1] at names
    dsimp only [k]
    rw [← Fan.parts,← names]
    simp only [branches,List.flatMap_map,List.map_flatMap,List.flatMap_assoc]
    apply List.flatMap_congr
    intro u hu
    apply List.flatMap_congr
    intro v hv
    have size : (u ++ v).length = (r x).k := by
      rw [List.length_append,Fan.mem.mp hu,Fan.mem.mp hv,lowBits,
        Nat.sub_add_cancel (h.valid x).group.1]
    rw [List.map_map]
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_apply,packet,List.reverse_reverse,concat_number (u ++ v) w,size]
  have count : Meter J fun x => 2^k x := by simpa only [List.length_map,Fan.length] using words.length
  refine (Frames.ordered (f := f) count words).congr fun x => ?_
  dsimp only [k]
  rw [pow_add,pow]; rfl

theorem Frames.weave {n : X → ℕ} {f : X → ℕ → β} (count : Meter J n)
    (lanes : ∀ z : Fin 12, Frames J fun x =>
      (List.range (n x)).map fun q => f x (12*q+z.val)) :
    Frames J fun x => (List.range (12*n x)).map (f x) := by
  have len : Meter J fun x => (indices n x).length := by simpa [indices] using count
  let R := rows J (indices n)
  have single (z : Fin 12) : Frames R fun i => [f i.1 (12*i.2+z.val)] := by
    apply Items.frame
    refine (lanes z).flat.congr fun b => ?_
    simp only [R,rows,indices,List.map_flatMap,List.map_map,Function.comp_def]
  have blocks (l : List (Fin 12)) :
      Frames R fun i => l.map fun z => f i.1 (12*i.2+z.val) := by
    induction l with
    | nil => exact (single 0).const []
    | cons z l ih => exact (single z).append ih
  have seq : (List.finRange 12).map Fin.val = List.range 12 := by
    apply List.ext_getElem <;> simp
  refine ((blocks (List.finRange 12)).join len).congr fun x => ?_
  rw [indices,List.flatMap_map,Header.blocks,← seq]
  simp only [List.map_map,Function.comp_def]

def strip (A : Advice Unit β) (s : Rectangle) :=
  (List.range (12*s.width)).map fun i => (answer A s.n)[s.stop-(i+1)]?.getD default

theorem Frames.strip {A : Advice Unit β} (lanes : ∀ z, Frames J fun x => laneData A z (r x)) :
    Frames J fun x => Unary.strip A (r x) := by
  have count : Meter J fun x => (r x).width := by
    simpa only [laneData,List.length_map,List.length_range] using (lanes 0).length
  exact Frames.weave (f := fun x i => (answer A (r x).n)[(r x).stop-(i+1)]?.getD default)
    count lanes

end CellularAutomata.Advice.Unary
