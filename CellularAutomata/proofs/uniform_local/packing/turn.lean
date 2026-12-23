import CellularAutomata.proofs.uniform_local.packing.sheets

/-!
# Reusing the page in place

The program takes a row of tap readings, not the address of a
predecessor or a chosen ticket. At the next boundary, every storage
cell can use the outputs of its own parallel receivers as its new
source vector. No head carries a page or a depth.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Station.Cursor

variable {σ E : Type} (G b : ℕ) (old : Page σ E)

def span := ((Fan.prefixes G).map fun v => 1+G*(v.length+2)+b).sum

def tape (r : Sample G σ E) :=
  (Fan.prefixes G).flatMap fun v => image v G b old r

def tags (r : Sample G σ E) :=
  (tape G b (fun _ _ _ => []) r).map Prod.fst

def storeAt := (tape G b old (fun _ _ _ _ => none)).map Prod.snd

theorem span_eq (r : Sample G σ E) : (tape G b old r).length = span G b := by
  simp [tape,List.length_flatMap,size,span]

theorem join (r : Sample G σ E) :
    (tags G b r).zip (storeAt G b old) = tape G b old r := by
  symm
  apply List.zip_of_prod
  · simp only [tags,tape,List.map_flatMap,image,row_map]
  simp only [storeAt,tape,List.map_flatMap,image,row_map]

private theorem gathered (r : Fin G → Reading σ E) (v : Word Bool)
    (l : List (Word Bool)) (short : ∀ u ∈ l, u.length ≤ G) :
    (l.map fun u => packet u G b old).foldr reader.receive (cells v r b []) =
      cells v r b (match decode r with
        | none => []
        | some (z,e) =>
          let u := v.take (G-z.1.val)
          if u ∈ l then recent b (old u z.2.1 z.2.2 ++ e.toList) else []) := by
  induction l with
  | nil => cases decode r <;> simp
  | cons u l ih =>
    rw [List.map_cons,List.foldr_cons,ih (fun w hw => short w (by simp [hw])),
      receive v u r (short u (by simp))]
    cases decode r with
    | none => rfl
    | some d =>
      obtain ⟨z,e⟩ := d
      by_cases hit : u = v.take (G-z.1.val)
      · simp [hit]
      simp [hit,Ne.symm hit]

variable (input : Feed G σ E) (k : ℕ)

theorem all_packets (v : Word Bool) (s : Bool) (i : σ) :
    ((Fan.prefixes G).map fun u => packet u G b (page b input k)).foldr reader.receive
      (cells v (input k v s i) b []) =
        cells v (input k v s i) b (page b input (k+1) v s i) := by
  rw [gathered G b _ _ _ _ (fun _ h => Fan.mem_prefixes.mp h),page]
  cases decode (input k v s i) with
  | none => rfl
  | some d =>
    obtain ⟨z,e⟩ := d
    have mem : v.take (G-z.1.val) ∈ Fan.prefixes G :=
      Fan.mem_prefixes.mpr ((List.length_take_le ..).trans (Nat.sub_le ..))
    simp [mem]

def run (time : ℕ) (w : Word (Tag (Files σ E) × Data σ E)) (s : Bool) (i : σ) :=
  reader.circuit.motor.tick^[time] (Receiver.ready (w.map (load s i)))

def work := (2*span G b+1)*span G b

theorem finished (time : ℕ) (enough : work G b ≤ time) (s : Bool) (i : σ) :
    ∃ u, run time (tape G b (page b input k) (input k)) s i = Shuttle.quiet u ∧
      u.map Receiver.showCell =
        (Fan.prefixes G).flatMap fun v => result v G b (page b input (k+1)) (input k) s i := by
  let x := fun v => cells v (input k v s i) b []
  let p := fun v => packet v G b (page b input k)
  let y := fun v => cells v (input k v s i) b (page b input (k+1) v s i)
  let l := Fan.prefixes G
  let t := (tape G b (page b input k) (input k)).map (load s i)
  have split : t = l.flatMap fun v => start v G b (page b input k) (input k) s i :=
    List.map_flatMap
  refine reader.records t (l.map p) ?_ l x p y ?_ ?_ (fun v _ => all_packets G b input k v s i)
    _ ?_ ?_ time ?_
  · simp only [split,List.filterMap_flatMap,sources,List.flatMap_map,p]
  · simp only [split,List.filterMap_flatMap,targets,x,p]
  · intro v _
    simp only [x,p,cells_size,packet_size,true_and]
    intro w hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    exact packet_size ..
  · rw [split,List.map_flatMap,List.map_flatMap]
    exact congrArg (List.flatMap · l) (funext fun v => places v G b _ (input k) s i _)
  · simp only [List.filterMap_flatMap,frame,l,y]
  simpa only [t,List.length_map,span_eq,work] using enough

theorem blank :
    storeAt G b (page b input 0) = List.replicate (span G b) (fun _ _ => none) := by
  let w := tape G b (page b input 0) (fun _ _ _ _ => none)
  have init : w.map Prod.snd = w.map (fun _ => fun _ _ => none) := by
    simp only [w,tape,List.map_flatMap,image,row_map,page]
    unfold values
    simp
  rw [storeAt,init,List.map_const',span_eq]

end CellularAutomata.UniformLocal.Pace.Packing.Station.Cursor
