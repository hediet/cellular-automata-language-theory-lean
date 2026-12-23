import CellularAutomata.proofs.advice_theory.chunks.tiers
import CellularAutomata.proofs.advice_theory.chunks.indexed.rows

/-!
# Comparing two different unary answers at a tier cap

On a prefix of length `i`, count the prefixes without a discrepancy.
An age of `i-a` buys `(c+1)*(i-a)` more letters. Eliminate the answer
of length `i` *before* observing this test at the witness mark on a
longer word. Only then eliminate the answer of the current length.
-/

namespace CellularAutomata.Advice.Tiers

open Indexed MenuTests

variable {X β : Type} [Alphabet X] [Alphabet β]

private theorem clean (P : Word X → Prop) (down : ∀ u v, u <+: v → P v → P u)
    (empty : P []) (test : Test P) (bill : Word X → ℕ) (qty : Qty bill) :
    Test fun w => P (w.take (w.length-bill w)) := by
  obtain ⟨C,spec⟩ := test
  let B := Advice.prefix_mem C.L
  have haveCount := (Row.of_closed (advice_prefix_mem_is_two_stage_advice C).rt_closed).count id
  refine (Qty.len.le (haveCount.add qty)).congr fun w => ?_
  let k := w.length-bill w
  have le : k ≤ w.length := Nat.sub_le ..
  have val (i) (hi : i < (B w).length) : (B w)[i] = true ↔ P (w.take (i+1)) := by
    simp [B,Advice.prefix_mem,List.extract,spec]
  change w.length ≤ (B w).countP id + bill w ↔ P (w.take k)
  have len : (B w).length = w.length := advice_len ..
  have parts (j) : (B w).countP id =
      ((B w).take j).countP id + ((B w).drop j).countP id := by
    rw [← List.countP_append,List.take_append_drop]
  constructor
  · intro enough
    by_contra fail
    have pos : 0 < k := by
      by_contra! z
      exact fail (by rwa [Nat.eq_zero_of_le_zero z,List.take_zero])
    have tail : ((B w).drop (k-1)).countP id = 0 := by
      rw [List.countP_eq_zero]
      intro b mem yes
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
      rw [List.getElem_drop] at yes
      exact fail (down _ _ (List.take_prefix_take_left (by omega)) ((val _ _).mp yes))
    have lim := List.countP_le_length (p := id) (l := (B w).take (k-1))
    rw [parts (k-1),tail] at enough
    rw [List.length_take] at lim
    omega
  intro good
  have head : ((B w).take k).countP id = ((B w).take k).length := by
    rw [List.countP_eq_length]
    intro b mem
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    rw [List.getElem_take]
    apply (val _ _).mpr
    rw [List.length_take] at hi
    exact down _ _ (List.take_prefix_take_left (by omega)) good
  rw [parts k,head,List.length_take,len,min_eq_left le]
  omega

abbrev Mark := Bool × Bool

variable {A : Advice Unit β} (cl : A.rt_closed) (c : ℕ)

def through (c : ℕ) (w : Word Mark) := w.length - (c+1)*w.countP Prod.fst

def Against (A : Advice Unit β) (c : ℕ) (w : Word (Mark × β)) :=
  (A (List.replicate w.length ())).take (through c (w.map Prod.fst)) <+: w.map Prod.snd

include cl in
theorem against : Test (Against A c) := by
  let X := (Mark × β) × β
  let P := fun w : Word X => w.map Prod.snd = w.map (fun x => x.1.2)
  have rt : Test P :=
    (Test.equal (fun x : X => [x.2]) (fun x => [x.1.2])).congr fun w => by
      simp only [P,List.map_eq_flatMap]
      rfl
  have down (u v : Word X) (pre : u <+: v) (good : P v) : P u := by
    unfold P at *
    rw [List.prefix_iff_eq_take.mp pre,List.map_take,List.map_take,good]
  have test := clean P down rfl rt _ ((Qty.marks (fun x : X => x.1.1.1)).mul (c+1))
  let π := fun _ : Mark × β => ()
  obtain ⟨C,ok⟩ := test
  refine ⟨(cl _ π).map C,fun w => ?_⟩
  rw [(cl _ π).spec]
  change (A.lift π).retainInput w ∈ C.L ↔ _
  rw [ok]
  let z := (A.lift π).retainInput w
  have fst : z.map Prod.fst = w := Advice.retainInput_fst ..
  have snd : z.map Prod.snd = A (List.replicate w.length ()) := by
    unfold z
    rw [Advice.retainInput_snd]
    simp [Advice.lift,π,List.map_const']
  have other : z.map (fun x => x.1.2) = w.map Prod.snd := by
    rw [← fst,List.map_map]; rfl
  have marks : z.countP (fun x => x.1.1.1) = (w.map Prod.fst).countP Prod.fst := by
    rw [← fst,List.map_map,List.countP_map]; rfl
  change z⟦*..z.length - (c+1)*z.countP (fun x => x.1.1.1)⟧.map Prod.snd =
    (z.take _).map (fun x => x.1.2) ↔ _
  have size : z.length = w.length := advice_len ..
  rw [List.map_take,List.map_take,snd,other,marks,size,Against,through,List.length_map,
    List.prefix_iff_eq_take,List.length_take,advice_len,List.length_replicate,
    min_eq_left (Nat.sub_le ..)]

def Compare (A : Advice Unit β) (c : ℕ) (z : Word Mark) :=
  ∃ q, q <+: z ∧ q.getLast?.map Prod.snd = some true ∧
    (A (List.replicate q.length ())).take (through c q) <+: A (List.replicate z.length ())

include cl in
theorem compare_test : Test (Compare A c) := by
  have last : Test fun w : Word (Mark × β) =>
      w.getLast?.map (fun x => x.1.2) = some true := by
    refine (Test.fold (fun _ x => x.1.2) false (· = true)).congr fun w => ?_
    cases w using List.reverseRecOn <;> simp [List.foldl_append]
  obtain ⟨C,spec⟩ := (last.conj (against cl c)).somePrefix
  let π := fun _ : Mark => ()
  refine ⟨(cl _ π).map C,fun w => ?_⟩
  rw [(cl _ π).spec]
  change (A.lift π).retainInput w ∈ C.L ↔ _
  rw [spec]
  let z := (A.lift π).retainInput w
  let y := A (List.replicate w.length ())
  have size : z.length = w.length := advice_len ..
  have fst : z.map Prod.fst = w := Advice.retainInput_fst ..
  have snd : z.map Prod.snd = y := by
    unfold z
    rw [Advice.retainInput_snd]
    simp [y,Advice.lift,π,List.map_const']
  have matchAt (i) (le : i ≤ w.length) : Against A c (z.take i) ↔
      (A (List.replicate i ())).take (through c (w.take i)) <+: y := by
    have fit : ((A (List.replicate i ())).take (through c (w.take i))).length ≤ i := by
      simp
    rw [Against,List.map_take,fst,List.map_take,snd,List.length_take,size,min_eq_left le,
      List.prefix_iff_eq_take,List.prefix_iff_eq_take,List.take_take,min_eq_left fit]
  have mark (z' : Word (Mark × β)) :
      (z'.map Prod.fst).getLast?.map Prod.snd = z'.getLast?.map (fun x => x.1.2) := by
    rw [List.getLast?_map,Option.map_map]; rfl
  constructor
  · rintro ⟨v,pre,_,flag,agree⟩
    change v <+: z at pre
    have le := pre.length_le.trans_eq size
    refine ⟨v.map Prod.fst,by rw [← fst]; exact pre.map _,by rwa [mark],?_⟩
    rw [List.length_map,List.prefix_iff_eq_take.mp pre,List.map_take,fst,
      List.length_take,size,min_eq_left le]
    exact (matchAt _ le).mp (by rwa [← List.prefix_iff_eq_take.mp pre])
  rintro ⟨q,pre,flag,agree⟩
  have le := pre.length_le
  have flag' : (z.take q.length).getLast?.map (fun x => x.1.2) = some true := by
    rwa [← mark,List.map_take,fst,← List.prefix_iff_eq_take.mp pre]
  refine ⟨z.take q.length,List.take_prefix ..,fun nil => ?_,flag',(matchAt _ le).mpr ?_⟩
  · simp [nil] at flag'
  rwa [← List.prefix_iff_eq_take.mp pre]

omit [Alphabet β] in
theorem at_witness {a i n : ℕ} (le : a ≤ i) (q : Word Mark)
    (len : q.length = i) (age : q.countP Prod.fst = i-a) :
    (A (List.replicate q.length ())).take (through c q) <+: A (List.replicate n ()) ↔
    (A (List.replicate i ())).take (cap c a i) <+: A (List.replicate n ()) := by
  rw [through,len,age,cap,Nat.succ_mul,Nat.add_comm (c*(i-a)),← Nat.sub_sub,
    Nat.sub_sub_self le]

end CellularAutomata.Advice.Tiers
