import CellularAutomata.proofs.uniform_local.packing.records
import CellularAutomata.proofs.uniform_local.packing.cursor
import CellularAutomata.proofs.uniform_local.packing.extraction

/-!
# The physical page at an address group

One copy of the receiver per terminal sign and slot. The group has
one entry per name, then `G` copies of the branch (entry, spelling,
tap), then `b` data sites. Only the taps and data carry source tokens.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Station.Cursor

variable {σ E X Y : Type} {G b : ℕ}

abbrev Files (σ E : Type) := Bool → σ → Reading σ E
abbrev Sample (G : ℕ) (σ E : Type) := Word Bool → Bool → σ → Fin G → Reading σ E
abbrev State (σ E : Type) := Receiver.Tape (Input σ E) (Cell σ E)

inductive Tag (F : Type)
  | gap
  | entry
  | tap (first : Bool) (key : Option Bool) (file : F)
  | data (first : Bool)
  deriving Inhabited, DecidableEq, Fintype

def load (sign : Bool) (i : σ) (p : Tag (Files σ E) × Data σ E) : State σ E :=
  match p.1 with
  | .gap => (none,none)
  | .entry => (none,some none)
  | .tap first key file =>
    (some (first,.inl key),some (some (.inl (key,file sign i),.inl key)))
  | .data first => (some (first,.inr p.2),some (some (.inr none,.inr p.2)))

def save : Receiver.Display (Cell σ E) → Option E
  | some (some (.inr x)) => x
  | _ => none

def row (v : Word Bool) (gap entry : X) (tap : Fin G → X) (data : Fin b → X) : Word X :=
  entry :: (List.finRange G).flatMap (fun j => List.replicate (v.length+1) gap ++ [tap j]) ++
    List.ofFn data

theorem row_size (v : Word Bool) (gap entry : X) (tap : Fin G → X) (data : Fin b → X) :
    (row v gap entry tap data).length = 1+G*(v.length+2)+b := by
  simp [row,List.length_flatMap,List.map_const']
  rw [show v.length+1+1 = v.length+2 from rfl]
  omega

theorem row_map (f : X → Y) (v : Word Bool) (gap entry : X) (t : Fin G → X) (d : Fin b → X) :
    (row v gap entry t d).map f = row v (f gap) (f entry) (fun j => f (t j)) (fun j => f (d j)) := by
  simp [row,List.map_flatMap,List.map_ofFn,Function.comp_def]

private theorem strip (f : X → Option Y) (v : Word Bool) (gap entry : X)
    (t : Fin G → X) (d : Fin b → X) (tk : Fin G → Y) (dk : Fin b → Y)
    (g : f gap = none) (a : ∀ j, f (t j) = some (tk j)) (c : ∀ j, f (d j) = some (dk j)) :
    (row v gap entry t d).filterMap f =
      (f entry).toList ++ (List.ofFn tk ++ List.ofFn dk) := by
  have tags (l : List (Fin G)) :
      (l.flatMap fun j => List.replicate (v.length+1) gap ++ [t j]).filterMap f = l.map tk := by
    induction l <;> simp_all
  have fam (l : List (Fin b)) : (l.map d).filterMap f = l.map dk := by
    induction l <;> simp_all
  cases h : f entry <;> simp [row,List.ofFn_eq_map,h,tags,fam]

variable (v : Word Bool) (G b : ℕ) (old : Page σ E) (r : Sample G σ E)

def values (j : Fin b) : Data σ E := fun s i => (old v s i).reverse[j.val]?

def site (j : Fin G) : Tag (Files σ E) :=
  .tap (decide (j.val = 0)) (digit v j) (fun s i => r v s i j)

def image : Word (Tag (Files σ E) × Data σ E) :=
  let blank : Data σ E := fun _ _ => none
  row v (.gap,blank) (.entry,blank) (fun j => (site v G r j,blank))
    (fun j : Fin b => (.data (decide (G+j.val = 0)),values v b old j))

variable (sign : Bool) (i : σ)

def start := (image v G b old r).map (load sign i)

def result : Word (Receiver.Display (Cell σ E)) :=
  row v none (some none)
    (fun j => some (some (.inl (digit v j,r v sign i j))))
    (fun j : Fin b => some (some (.inr (values v b old j sign i))))

theorem size : (image v G b old r).length = 1+G*(v.length+2)+b := row_size ..

private theorem marks (x : Fin G → X) (y : Fin b → X) :
    (List.ofFn fun j => (decide (j.val = 0),x j)) ++
      (List.ofFn fun j => (decide (G+j.val = 0),y j)) =
        Receiver.tokens (List.ofFn x ++ List.ofFn y) := by
  cases G with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => simp [List.ofFn_succ,Receiver.tokens,List.map_ofFn,Function.comp_def]
  | succ G => simp [List.ofFn_succ,Receiver.tokens,List.map_ofFn,Function.comp_def]

theorem sources :
    (start v G b old r sign i).filterMap Prod.fst = Receiver.tokens (packet v G b old) := by
  rw [start,image,row_map,packet,← marks]
  exact strip _ _ _ _ _ _ _ _ rfl (fun _ => rfl) (fun _ => rfl)

private theorem zip {n : ℕ} (f : Fin n → X) (g : Fin n → Y) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun j => (f j,g j) := by
  simp only [List.ofFn_eq_map,List.zip_map']

theorem targets :
    (start v G b old r sign i).filterMap Prod.snd =
      Receiver.block (cells v (r v sign i) b []) (packet v G b old) := by
  rw [start,image,row_map,Receiver.block,cells,store,packet,List.zip_append (by simp),
    zip,zip,List.map_append,List.map_ofFn,List.map_ofFn]
  exact strip _ _ _ _ _ _ _ _ rfl (fun _ => rfl) (by intro j; simp [load]; rfl)

theorem places (y : Page σ E) :
    (result v G b y r sign i).map Option.isSome =
      (start v G b old r sign i).map Broadcast.active := by
  rw [result,row_map,start,image,row_map,row_map]
  rfl

theorem frame :
    (result v G b old r sign i).filterMap id =
      Receiver.frame (cells v (r v sign i) b (old v sign i)) := by
  rw [result,Receiver.frame,cells,store,List.map_append,List.map_ofFn,List.map_ofFn]
  exact strip _ _ _ _ _ _ _ _ rfl (fun _ => rfl) (fun _ => rfl)

theorem saved :
    (result v G b old r sign i).map save =
      (image v G b old r).map fun p => p.2 sign i := by
  rw [result,row_map,image,row_map]
  rfl

end CellularAutomata.UniformLocal.Pace.Packing.Station.Cursor
