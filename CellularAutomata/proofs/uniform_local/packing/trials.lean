import CellularAutomata.proofs.uniform_local.packing.extraction

/-!
# Verification and repair on an address fan

Both passes start at the unmarked trunk and use the same header and
upper address tree. Only the low-cost final `G+L` columns are private
to a probe. The size bound allows arbitrary clustering of the probes.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Rectangle.Trial

open Script

abbrev Probe (β : Type) := Word Bool × Word (Option β)
abbrev Reports (β : Type) := Finset (Word Bool × Word β)

variable {β : Type} (r : Rectangle)

def Good (e : Probe β) := e.1.length = r.k ∧ e.2.length = r.L

def group (e : Probe β) := e.1.take (r.k-r.G)

def branch (e : Probe β) :=
  call ((e.1.drop (r.k-r.G)).map digit ++ e.2.map (key ∘ Gate.check))

def fan (s : List (Probe β)) (a : ℕ) :=
  seq (write (r.header.drop (r.n-r.d)))
    (Fan.tree digit a (r.k-r.G) (Fan.group (group r) s (branch r)))

variable {r} {s : List (Probe β)} (ok : r.Valid) (good : ∀ e ∈ s, Good r e)

theorem depth (r : Rectangle) (s : List (Probe β)) (a : ℕ) :
    (fan r s a).depth ≤ 1+a+1 := by
  refine max_le (Nat.zero_le _) (Fan.tree_depth _ _ _ _ fun u _ => ?_)
  exact Fan.group_depth (group r) s (branch r) (d := 0) (fun _ _ => le_rfl) u

include ok good

theorem size (a : ℕ) :
    (fan r s a).size ≤ r.layout a + 3*(r.G+r.L)*s.length := by
  have upper := Fan.group_size digit (group r) s (branch r) a (r.k-r.G) (3*(r.G+r.L))
    (by
      intro e he
      obtain ⟨one,two⟩ := good _ he
      have := ok.live
      simp only [branch,call_size,List.length_append,List.length_map,List.length_drop,one,two]
      omega)
  have := ok.suffix
  rw [fan,Script.size,Script.size,List.length_drop,header_length,layout,Nat.mul_comm (3*_)]
  unfold stem
  omega

theorem visit (a : ℕ) (w : Word (Label β)) :
    w ∈ ((fan r s a).visit (List.replicate (r.n-r.d) (blank β))).2 ↔
      ∃ e ∈ s, w = r.query e.1 e.2 := by
  have head : List.replicate (r.n-r.d) (blank β) ++ r.header.drop (r.n-r.d) = r.header := by
    rw [← plain_header ok,List.take_append_drop]
  simp only [fan,Script.visit,head,List.nil_append,Fan.group_visit,branch,call_visit,
    List.mem_singleton]
  refine exists_congr fun e => and_congr_right fun he => ?_
  have len : (group r e).length = r.k-r.G := by simp [group,(good _ he).1]
  rw [and_iff_right len,List.append_assoc,← List.append_assoc ((group r e).map digit),
    group,← List.map_append,List.take_append_drop]
  simp only [query,input,List.map_append,List.map_map]
  rfl

omit ok good
variable [Alphabet β]

theorem read (C : Tests β) (z : Fin 12) {a m t : ℕ} {p : Script (Label β)}
    (valid : r.Valid) (all : ∀ e ∈ s, Good r e)
    (sub : ∀ w ∈ ((fan r s a).visit (List.replicate (r.n-r.d) (blank β))).2,
      w ∈ (p.visit []).2)
    (fits : p.depth ≤ m) (time : p.size+r.n ≤ t)
    {ds : Word Bool} {v : Word (Option β)} (mem : (ds,v) ∈ s) :
    reply (C (r.lane z)).toCellAutomaton p m t (r.query ds v) =
      some ((C (r.lane z)).accepts (r.query ds v)) := by
  have asked : r.query ds v ∈ (p.visit []).2 := sub _ ((visit valid all a _).mpr ⟨_,mem,rfl⟩)
  have len : (r.query ds v).length = r.n := by
    obtain ⟨one,two⟩ := all _ mem
    simp only [query,input,List.length_append,List.length_map,header_length]
    rw [one,two,Nat.add_comm r.k r.L,(dimensions valid).1]
  have pos := (dimensions valid).2.1
  have := (dimensions valid).1
  exact reply_eq _ _ fits asked (by omega) (by omega)

def checks (r : Rectangle) (pool : Reports β) : Finset (Probe β) :=
  (pool.filter fun e => e.1.length = r.k ∧ e.2.length = r.L).image fun e => (e.1,e.2.map some)

def repairs (r : Rectangle) (miss : Finset (Word Bool)) : Finset (Probe β) :=
  (miss ×ˢ (Finset.range r.L ×ˢ (Finset.univ : Finset β))).image fun q =>
    (q.1,r.mask q.2.1 q.2.2)

theorem checks_good (pool : Reports β) (e : Probe β) (he : e ∈ checks r pool) : Good r e := by
  obtain ⟨x,mem,rfl⟩ := Finset.mem_image.mp he
  simpa [Good] using (Finset.mem_filter.mp mem).2

theorem repairs_good {miss : Finset (Word Bool)} (bits : miss ⊆ book r.k)
    (e : Probe β) (he : e ∈ repairs r miss) : Good r e := by
  obtain ⟨x,mem,rfl⟩ := Finset.mem_image.mp he
  have := mem_book.mp (bits (Finset.mem_product.mp mem).1)
  simp [Good,mask,this]

end CellularAutomata.UniformLocal.Pace.Packing.Rectangle.Trial
