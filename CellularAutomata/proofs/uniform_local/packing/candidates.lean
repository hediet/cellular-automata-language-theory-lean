import CellularAutomata.proofs.uniform_local.packing.probes

/-!
# Enumerating candidates without knowing the good addresses

Every terminal contributes a bounded number of reports. The prefix
station supplies only the group. Read the remaining address from
the packet's tags, not from the station's physical location.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Rectangle

variable {β : Type} {r : Rectangle} {ds : Word Bool}

private def bit (x : Label β) := match x.gate with
  | some (.bit d) => d
  | _ => false

def code (r : Rectangle) (u : Word (Label β)) :=
  (u.drop (r.ask β).stem.length).map bit

theorem raw_eq (r : Rectangle) (ds : Word Bool) :
    r.raw ds = (r.ask β).stem ++ ds.map (fun d => key (.bit d)) := by
  simp [raw,input,ask,Function.comp_def]

@[simp] theorem raw_code (r : Rectangle) (ds : Word Bool) :
    r.code (r.raw (β := β) ds) = ds := by
  rw [code,raw_eq,List.drop_left,List.map_map]
  exact List.map_id _

theorem raw_injective (r : Rectangle) : Function.Injective (r.raw (β := β)) := by
  intro a b h
  simpa only [raw_code] using congrArg r.code h

theorem raw_mem (bits : ds.length = r.k) : r.raw ds ∈ (r.ask β).words := by
  let b : Fin r.k → Bool := fun i => ds[i.val]'(by rw [bits]; exact i.isLt)
  refine mem_variants.mpr ⟨b,?_⟩
  rw [address_eq]
  apply congrArg r.raw
  exact List.ext_getElem (by simp [bits]) (fun i _ _ => by simp [b])

theorem raw_length (ok : r.Valid) (bits : ds.length = r.k) :
    (r.raw (β := β) ds).length = r.n := by
  simp [raw,input,bits,(dimensions ok).1]

private theorem low {m : ℕ} (long : (r.ask β).stem.length + (r.k-r.G) ≤ m) :
    (r.code ((r.raw (β := β) ds).take m)).take (r.k-r.G) = ds.take (r.k-r.G) := by
  rw [code,List.drop_take,List.map_take,List.take_take,min_eq_left (by omega)]
  exact congrArg (List.take _) (raw_code (β := β) r ds)

variable [Alphabet β]

private theorem high (ok : r.Valid) (bits : ds.length = r.k) (z : Fin 12) (y : Word β) :
    ((r.payload z y ds).take r.G).map Prod.fst = ds.drop (r.k-r.G) := by
  have pos : 0 < 2^r.k := by positivity
  have small : number ds < 2^r.k := bits ▸ number_lt ds
  have same : digits r.k (number ds) = ds := by rw [← bits,digits_number]
  obtain ⟨a,b⟩ := ok.group
  apply List.ext_getElem (by rw [List.length_map,List.length_take,payload_length,List.length_drop]; omega)
  intro i _ hi
  simp only [List.getElem_map,List.getElem_take,payload,List.getElem_range,value,tag,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,same,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt small,zero_add,List.getElem?_eq_getElem hi,Option.getD_some]

abbrev Ticket (T : Reader (Label β) β) (D : ℕ) :=
  Word (Label β) × Fin (2*bins D) × Bool × T.Slot

variable (r) (T : Reader (Label β) β) (D H B : ℕ) (z : Fin 12)

def stations (β : Type) [Alphabet β] :=
  (Finset.range (r.k+1)).biUnion fun l =>
    (Finset.univ : Finset (Fin l → Bool)).image (address (r.ask β).stem (r.ask β).bit)

private theorem stations_eq :
    r.stations β = nodes (r.ask β).stem (r.ask β).bit r.k := by
  ext x
  simp only [stations,nodes,Finset.mem_biUnion,mem_variants,Finset.mem_image,
    Finset.mem_univ,true_and]

def tickets : Finset (Ticket T D) :=
  (r.stations β ×ˢ
    (Finset.univ : Finset (Fin (2*bins D) × Bool × T.Slot))).filter fun c =>
      r.n < c.1.length+r.G ∧ boundary D H B c.2.1.val * B < c.1.length

def report (c : Ticket T D) : Word Bool × Word β :=
  let k := boundary D H B c.2.1.val
  let q := c.1.length-(k*B+1)
  let p : ℤ := if c.2.2.1 then q else -↑q
  let v := buffer (reader (r.lane z)).ca T c.1 r.n r.G B r.L k p c.2.2.2
  ((r.code c.1).take (r.k-r.G) ++ (v.take r.G).map Prod.fst,v.map Prod.snd)

def pool := (r.tickets T D H B).image (r.report T D H B z)

def multiplicity := 8*bins D*Fintype.card T.Slot

theorem count : (r.tickets T D H B).card ≤ multiplicity T D * 2^r.k := by
  apply (Finset.card_filter_le ..).trans
  rw [Finset.card_product,stations_eq,Finset.card_univ,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  apply (Nat.mul_le_mul_right _ (size_nodes ..)).trans
  exact le_of_eq (by unfold multiplicity; ring)

variable {r T D H B}

theorem candidate (ok : r.Valid) (bits : ds.length = r.k) (wide : D*B ≤ 2^r.k)
    {A : Advice Unit β} (hit : Available T (lifted A) D H r.G B (r.raw ds)) :
    (ds,expected A r z ds) ∈ r.pool T D H B z := by
  let x := r.raw (β := β) ds
  have len := raw_length (β := β) ok bits
  obtain ⟨j,p,i,safe,near,all⟩ := hit
  let k := boundary D H B j.val
  let m := k*B+p.natAbs+1
  change m ≤ x.length at safe
  change x.length < m+r.G at near
  have head : (r.ask β).stem.length+r.k = x.length := by
    simp only [x,raw_eq,List.length_append,List.length_map,bits]
  have start : (r.ask β).stem.length+(r.k-r.G) ≤ m := by have := ok.group.1; omega
  let c : Ticket T D := (x.take m,j,decide (0 ≤ p),i)
  have size : c.1.length = m := List.length_take_of_le safe
  have ticket : c ∈ r.tickets T D H B := by
    rw [tickets,stations_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_nodes (raw_mem bits) (by omega) (by omega),Finset.mem_univ _⟩,?_⟩
    rw [size,← len]
    exact ⟨near,by change k*B < m; unfold m; omega⟩
  refine Finset.mem_image.mpr ⟨c,ticket,?_⟩
  obtain ⟨good,eq⟩ := observe z ok (answer_length A r.n) wide bits
  let obs := (reader (β := β) (r.lane z)).ca
  have raw : (lifted A).retainInput x = x.zip (answer A r.n) := annotated A len
  have read := all _ obs r.L (raw.symm ▸ good)
  have packet_eq : packet obs ((lifted A).retainInput x) = r.payload z (answer A r.n) ds :=
    (congrArg (packet obs) raw).trans eq
  let v := buffer obs T (x.take m) r.n r.G B r.L k p i
  change recent _ (buffer obs T (x.take m) x.length r.G B r.L k p i) = _ at read
  have sizeX : x.length = r.n := len
  rw [packet_eq,payload_length,sizeX] at read
  have full : v = r.payload z (answer A r.n) ds := by
    have fit : v.length ≤ r.L := capacity ..
    change recent r.L v = _ at read
    rwa [recent,Nat.sub_eq_zero_of_le fit,List.drop_zero] at read
  have place : (if c.2.2.1 then (↑(c.1.length-(k*B+1)):ℤ) else -↑(c.1.length-(k*B+1))) = p := by
    rw [size]
    change (if decide (0 ≤ p) then _ else _) = _
    simp only [m,decide_eq_true_eq]
    split <;> omega
  unfold report
  dsimp only
  rw [place]
  change ((r.code (x.take m)).take _ ++ (v.take _).map Prod.fst,v.map Prod.snd) = _
  rw [full,high ok bits,low start,List.take_append_drop]
  rfl

end CellularAutomata.UniformLocal.Pace.Packing.Rectangle
