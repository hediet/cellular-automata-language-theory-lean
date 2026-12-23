import CellularAutomata.proofs.uniform_local.packing.exchange

/-!
# Reading a whole receiver tape in place

The second track has three kinds of sites: gaps, delimiters, and
records. Reconstruct the physical output, not just its subsequence
at active sites. This lets the next round use the previous result
at the very same cell.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Receiver

variable {A X Q I Y : Type}

abbrev Display (X : Type) := Option (Option X)

def showCell (c : Tape A X) : Display X := c.2.map (Option.map Prod.fst)

def block (x : Word X) (w : Word A) : Word (Symbol A X) :=
  none :: (x.zip w).map some

private theorem restore {u v : Word (Option Y)}
    (mask : u.map Option.isSome = v.map Option.isSome)
    (active : u.filterMap id = v.filterMap id) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    obtain _|⟨b,v⟩ := v
    · simp at mask
    cases a <;> cases b <;> simp_all <;> apply ih rfl <;> simp_all

private theorem count {u v : Word (Option Y)}
    (mask : u.map Option.isSome = v.map Option.isSome) :
    (u.filterMap id).length = (v.filterMap id).length := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    obtain _|⟨b,v⟩ := v
    · simp at mask
    cases a <;> cases b <;> simp_all <;> exact ih rfl

private theorem cover (f : I → Word Y) (l : List I) (w : Word Y)
    (len : w.length = (l.flatMap f).length)
    (part : ∀ p i q, l = p ++ i :: q →
      (w.drop (p.flatMap f).length).take (f i).length = f i) :
    w = l.flatMap f := by
  induction l generalizing w with
  | nil => exact List.eq_nil_of_length_eq_zero len
  | cons i l ih =>
    have first : w.take (f i).length = f i := part [] i l rfl
    have tail : w.drop (f i).length = l.flatMap f := by
      apply ih
      · simp [len]
      intro p j q eq
      rw [List.drop_drop]
      simpa using part (i :: p) j q (by simp [eq])
    rw [← List.take_append_drop (f i).length w,first,tail,List.flatMap_cons]

private theorem fold_length (P : Receiver A X Q) (x : Word X) {s : List (Word A)}
    (size : ∀ w ∈ s, w.length = x.length) :
    (s.foldr P.receive x).length = x.length := by
  induction s with
  | nil => rfl
  | cons w s ih =>
    have tail := ih (fun z hz => size z (by simp [hz]))
    simp [receive,tail,size w (by simp)]

theorem records (P : Receiver A X Q) (t : Word (Tape A X)) (s : List (Word A))
    (src : t.filterMap Prod.fst = s.flatMap tokens)
    (l : List I) (x : I → Word X) (v : I → Word A) (y : I → Word X)
    (dst : t.filterMap Prod.snd = l.flatMap fun i => block (x i) (v i))
    (width : ∀ i ∈ l, (v i).length = (x i).length ∧ ∀ w ∈ s, w.length = (x i).length)
    (out : ∀ i ∈ l, s.foldr P.receive (x i) = y i)
    (d : Word (Display X)) (mask : d.map Option.isSome = t.map Broadcast.active)
    (data : d.filterMap id = l.flatMap fun i => frame (y i))
    (k : ℕ) (budget : (2*t.length+1)*t.length ≤ k) :
    ∃ u, P.circuit.motor.tick^[k] (ready t) = Shuttle.quiet u ∧ u.map showCell = d := by
  obtain ⟨u,done,keep,reads⟩ := P.process t s src k budget
  have count' : (u.map showCell).map Option.isSome = d.map Option.isSome := by
    simp only [List.map_map,Function.comp_def,showCell,Option.isSome_map]
    exact keep.trans mask.symm
  refine ⟨u,done,restore count' ?_⟩
  have project : (u.map showCell).filterMap id = read u := by
    simp [showCell,read,List.filterMap_map,List.map_filterMap]
  have len := count count'
  rw [project,data] at len ⊢
  apply cover _ _ _ len
  intro p i q eq
  have mem : i ∈ l := by simp [eq]
  let slots := fun a => block (x a) (v a)
  have same (a) (ha : a ∈ l) : (y a).length = (x a).length := by
    rw [← out a ha]
    exact P.fold_length _ (width a ha).2
  have pos : (p.flatMap fun j => frame (y j)).length = (p.flatMap slots).length := by
    rw [List.length_flatMap,List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro j hj
    have h : j ∈ l := by simp [eq,hj]
    simp [frame,slots,block,same j h,(width j h).1]
  have loaded : Holds (p.flatMap slots).length (x i) (t.filterMap Prod.snd) := by
    refine ⟨v i,(width i mem).1,p.flatMap slots,q.flatMap slots,rfl,?_⟩
    rw [dst,eq,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    rfl
  rw [pos,show (frame (y i)).length = (x i).length+1 by simp [frame,same i mem],
    reads _ _ loaded (width i mem).2,out i mem]

end CellularAutomata.UniformLocal.Pace.Packing.Receiver
