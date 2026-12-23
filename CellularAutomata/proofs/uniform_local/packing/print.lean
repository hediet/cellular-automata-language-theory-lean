import CellularAutomata.proofs.uniform_local.packing.ports
import CellularAutomata.proofs.uniform_local.packing.passes

/-!
# Which proposals are actually printed?

At each station and each fixed mesh/sign/slot, skip the empty name
and discard incomplete buffers. This tests neither the boundary
number nor the time the station dies. The resulting list agrees
with the ticket filter in station order, including duplicates.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Rectangle.Extract

open Station

variable {β : Type} [Alphabet β] (r : Rectangle) (p : Script (Wire β)) (m : ℕ)
    (T : Reader (Label β) β) (z : Fin 12) (D H : ℕ) (u : Word Bool)
    (f : Ports r.G m) (j : Fin (2*bins D)) (s : Bool) (i : T.Slot)

private def keyOf (w : Word (Bool × β)) := (u ++ (w.take r.G).map Prod.fst,w.map Prod.snd)

def prints : List (Word Bool × Word β) :=
  let B := epoch r.L
  let xs := Cursor.capture B (j.val*(H/scale D)) r.G r.L (Cursor.stride*B)
    (stream r p m T z f) s i (3*H/B)
  ((Fan.prefixes r.G).zip (xs.getD [])).filterMap fun a =>
    if a.1 ≠ [] ∧ a.2.length = r.L then some (keyOf r u a.2) else none

def request (v : Word Bool) : Option (Word Bool × Word β) :=
  let c : Ticket T D := (r.raw (u ++ v),j,s,i)
  let y := r.report T D H (epoch r.L) z c
  if r.n < c.1.length+r.G ∧ boundary D H (epoch r.L) j.val * epoch r.L < c.1.length ∧
      y.2.length = r.L then some y else none

variable {r p m u f T D H} (ready : r.Ready T D H (epoch r.L))
    (bits : u.length = r.k-r.G) (link : Linked r p m u f)
    {l : ℕ} (g : r.G = 2*l) (power : r.L = 2^l)

include ready bits

private theorem name_length {v : Word Bool} (short : v.length ≤ r.G) :
    let x := r.raw (β := β) (u ++ v)
    x = r.stemWord u ++ v.map digit ∧
      x.length = (r.stemWord (β := β) u).length+v.length ∧
      x.length ≤ 2*H ∧ (r.n < x.length+r.G ↔ v ≠ []) := by
  have eq : r.raw (β := β) (u ++ v) = r.stemWord u ++ v.map digit := by
    rw [raw_eq,List.map_append,stemWord,List.append_assoc]; rfl
  have head := stem_size_group ready.valid bits β
  have band := ready.band
  dsimp only
  refine ⟨eq,by rw [eq,List.length_append,List.length_map],?_⟩
  rw [eq,List.length_append,List.length_map,ne_eq,← List.length_eq_zero_iff]
  omega

private theorem received {v : Word Bool} (short : v.length ≤ r.G)
    (live : boundary D H (epoch r.L) j.val * epoch r.L <
      (r.raw (β := β) (u ++ v)).length) :
    boundary D H (epoch r.L) j.val < 3*H/epoch r.L := by
  have small := (name_length ready bits short).2.2.1
  have room : epoch r.L ≤ H := (Nat.le_mul_of_pos_left _ (by unfold scale; omega)).trans ready.room
  apply (Nat.le_div_iff_mul_le ready.positive).mpr
  rw [Nat.succ_mul]
  omega

include link power

private theorem one {v : Word Bool} (short : v.length ≤ r.G) :
    let k := boundary D H (epoch r.L) j.val
    let buf := page r.L (stream r p m T z f) k v s i
    (if v ≠ [] ∧ buf.length = r.L then some (keyOf r u buf) else none) =
      request r T z D H u j s i v := by
  obtain ⟨name,len,_,late⟩ := name_length ready bits short
  let k := boundary D H (epoch r.L) j.val
  let x := r.raw (β := β) (u ++ v)
  have pow := clocks_eq r power
  by_cases live : k*epoch r.L < x.length
  · have ok := delivers _ (stem_size_group ready.valid bits β)
      (feeds T z link pow) r.L k v short (live.trans_eq len) s i
    dsimp only at ok
    rw [← name,side,show ((x.length:ℤ)-1-↑(k*epoch r.L)) = ↑(x.length-(k*epoch r.L+1))
      by omega] at ok
    have first : (u ++ v).take (r.k-r.G) = u := by rw [← bits,List.take_left]
    simp only [k,x] at live ok
    simp only [request,report,raw_code,first,late,live,true_and,ok,keyOf,List.length_map]
  have ended : (r.stemWord (β := β) u).length+v.length ≤ k*epoch r.L :=
    len.symm.le.trans (le_of_not_gt live)
  have empty := off T z link pow short (k := j.val*(H/scale D)/epoch r.L) ended s i
  have pos := ready.valid.live
  simp only [k,x,boundary] at live
  simp [request,boundary,live,empty,pos.ne]

include g

theorem printed :
    prints r p m T z D H u f j s i =
      (Fan.prefixes r.G).filterMap (request r T z D H u j s i) := by
  let k := boundary D H (epoch r.L) j.val
  have limit := time ready.valid g power
  by_cases early : k < 3*H/epoch r.L
  · have save := Cursor.capture_eq _ _ ready.positive limit.le
      (show j.val*(H/scale D)/epoch r.L+1 < 3*H/epoch r.L from early)
      (stream r p m T z f) s i
    have zip {X Y : Type} (w : Word X) (f : X → Y) :
        w.zip (w.map f) = w.map (fun a => (a,f a)) := by
      simpa using (List.zip_map' (l := w) (f := id) (g := f))
    simp only [prints,save,Option.getD_some,zip,List.filterMap_map]
    apply List.filterMap_congr rfl
    exact fun _ hv => one z j s i ready bits link power (Fan.mem_prefixes.mp hv)
  have empty : Cursor.capture (epoch r.L) (j.val*(H/scale D)) r.G r.L
      (Cursor.stride*epoch r.L) (stream r p m T z f) s i (3*H/epoch r.L) = none := by
    unfold k boundary at early
    simp [Cursor.capture,Cursor.latched _ _ ready.positive,early]
  simp [prints,empty]
  intro v short
  have dead := mt (received j ready bits short) early
  simp [request,dead]

end CellularAutomata.UniformLocal.Pace.Packing.Rectangle.Extract
