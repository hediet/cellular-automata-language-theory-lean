import CellularAutomata.proofs.advice_theory.chunks.offers

/-!
# Every available packet occurs in the physical trials

Locate the station by its input, not its reported key. The low
digits agree, but the station may be a proper prefix of the address.
The unprinted cases are charged to the actual discard budget.
-/

namespace CellularAutomata.Advice.Unary.Offers

open UniformLocal.Pace.Packing Station Rectangle

variable {β : Type} [Alphabet β] {T : Reader (Label β) β} {D : ℕ} {r : Rectangle}
    {u v : Word Bool} {z : Fin 12}

private theorem station {x : Word (Label β)} (mem : x ∈ r.stations β) :
    ∃ ds : Word Bool, ds.length ≤ r.k ∧ x = r.raw ds := by
  obtain ⟨k,hk,hit⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hit
  refine ⟨List.ofFn b,by rw [List.length_ofFn]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hk),?_⟩
  rw [raw_eq,address,List.map_ofFn]
  rfl

private theorem reach (ok : r.Valid) (pow : 2^r.clocks = epoch r.L)
    (bits : u.length = r.k-r.G) (short : v.length ≤ r.G) (c : Channel T D)
    (live : boundary D (r.n-r.G) (epoch r.L) c.1.val*epoch r.L <
      (r.raw (β := β) (u ++ v)).length) :
    let p := record T (r.lane z) D r u c v
    r.report T D (r.n-r.G) (epoch r.L) z (r.raw (u ++ v),c) =
      (u ++ (p.take r.G).map Prod.fst,p.map Prod.snd) := by
  let k := boundary D (r.n-r.G) (epoch r.L) c.1.val
  have eq : r.raw (β := β) (u ++ v) = r.stemWord u ++ v.map digit := by
    rw [raw_eq,List.map_append,stemWord,List.append_assoc]; rfl
  have on : k*epoch r.L < (r.stemWord (β := β) u).length+v.length := by
    rwa [eq,List.length_append,List.length_map] at live
  have data := delivers _ (Extract.stem_size_group ok bits β)
    (Terminal.delivers T (r.lane z) pow) r.L k v short on c.2.1 c.2.2
  have pos : side (r.raw (β := β) (u ++ v)).length (k*epoch r.L) c.2.1 =
      (if c.2.1 then (↑((r.raw (β := β) (u ++ v)).length-(k*epoch r.L+1)) : ℤ)
        else -↑((r.raw (β := β) (u ++ v)).length-(k*epoch r.L+1))) := by
    simp only [k,side]
    split <;> omega
  have low : (u ++ v).take (r.k-r.G) = u := by rw [← bits,List.take_left]
  dsimp only at data
  rw [← eq,pos] at data
  simp only [record,report,raw_code,low]
  unfold k at data
  rw [data]

theorem offered {A : Advice Unit β} (ready : r.Ready T D (r.n-r.G) (epoch r.L))
    (pow : 2^r.clocks = epoch r.L) (bits : u.length = r.k-r.G) (high : v.length = r.G)
    (cover : T.Covers (lifted A).retainInput) (cost : UniformLocal.Pace.Bounds T D)
    (safe : ¬Far T (lifted A) r.G (r.raw (u ++ v))) :
    (v,expected A r z (u ++ v)) ∈ all T (r.lane z) D r u := by
  have ok := ready.valid
  have len : (u ++ v).length = r.k := by
    rw [List.length_append,bits,high,Nat.sub_add_cancel ok.group.1]
  have hit := available cover cost (by rw [raw_length ok len]; exact ready.band)
    ready.positive ready.room safe
  obtain ⟨⟨x,c⟩,ticket,found⟩ := Finset.mem_image.mp (candidate z ok len ready.wide hit)
  obtain ⟨mem,late,live⟩ := Finset.mem_filter.mp ticket
  obtain ⟨ds,small,eq⟩ := station (Finset.mem_product.mp mem).1
  change x = r.raw ds at eq
  subst x
  let us := ds.take (r.k-r.G)
  let vs := ds.drop (r.k-r.G)
  have size : (r.raw (β := β) ds).length + r.k = r.n+ds.length := by
    rw [raw_eq,List.length_append,List.length_map,← Extract.stem_size ok β]
    omega
  change r.n < (r.raw (β := β) ds).length+r.G at late
  have lo : us.length = r.k-r.G := by unfold us;rw [List.length_take];omega
  have hi : vs.length ≤ r.G := by unfold vs;rw [List.length_drop];omega
  have concat : us ++ vs = ds := List.take_append_drop _ _
  have same := reach (z := z) ok pow lo hi c (by rw [concat];exact live)
  rw [← concat] at found
  let p := record T (r.lane z) D r us c vs
  have payload : (us ++ (p.take r.G).map Prod.fst,p.map Prod.snd) =
      (u ++ v,expected A r z (u ++ v)) := same.symm.trans found
  obtain ⟨keys,letters⟩ := Prod.mk.inj payload
  obtain ⟨first,second⟩ := List.append_inj keys (lo.trans bits.symm)
  have full : p.length = r.L := by
    rw [← List.length_map (f := Prod.snd),letters,expected_length]
  rw [← first]
  exact List.mem_flatMap.mpr ⟨c,by simp [channels],List.mem_map.mpr
    ⟨vs,Fan.mem_prefixes.mpr hi,(complete r full).trans (Prod.ext second
      (by rw [letters,first]))⟩⟩

end CellularAutomata.Advice.Unary.Offers
