import CellularAutomata.proofs.advice_theory.chunks.shutter
import CellularAutomata.proofs.advice_theory.chunks.panel

/-!
# A panel for a whole address group

The first site gets the clock, the last is a spacer. The intervening
sites store their fixed role and the receivers for every sign and slot.
Only a tap uses a dynamic input. Keep all data sites, including empty
ones, so the output still has a fixed number of cells per prefix.
-/

namespace CellularAutomata.Advice.Unary.Plate

open UniformLocal.Pace.Packing Station Cursor Refresh

abbrev Mark := Tag (Files Unit Unit)
abbrev Site (σ E : Type) := Shutter ⊕ Option (Mark × Bank σ E × Option E)

variable {σ E X : Type} {G b B : ℕ}

def marks (G b : ℕ) : Word Mark := tags G b fun _ _ _ _ => none

@[simp] theorem marks_size (G b : ℕ) : (marks G b).length = span G b := by
  simp [marks,tags,span_eq]

def ink (tag : Mark) (file : Files σ E) : Tag (Files σ E) :=
  match tag with
  | .gap => .gap
  | .entry => .entry
  | .data first => .data first
  | .tap first bit _ => .tap first bit file

def lookup : Option (Site σ E) → Option (Bank σ E)
  | some (.inr (some (_,v,_))) => some v
  | _ => none

def display : Site σ E → Option (Option E)
  | .inr (some (.data _,_,x)) => some x
  | _ => none

def pad : Site σ E := .inr none

variable (timer : X → Bool × Bool) (file : X → Files σ E) (s : Bool) (i : σ)

def machine : Panel X (Option Bool) (Site σ E) (Option E) where
  step x cmd l cell r :=
    match cell with
    | .inl state =>
      let next := advance state (timer x).1 (timer x).2
      (.inl next.1,next.2)
    | .inr none => (pad,cmd)
    | .inr (some (tag,v,data)) =>
      let saved := if cmd = some true then saveAt v s i else data
      let next := if cmd.isSome then reset (ink tag (file x)) v (lookup r).isNone
        else runMotor (lookup l) v (lookup r)
      (.inr (some (tag,next,saved)),cmd)
  read := display

def empty (tag : Mark) : Site σ E := .inr (some (tag,(fun _ _ => ((none,none),none,none)),none))

def layout (σ E : Type) (G b : ℕ) : Word (Site σ E) :=
  .inl initial :: ((marks G b).map empty ++ [pad])

def result (G b : ℕ) (p : Page σ E) :=
  (Fan.prefixes G).flatMap fun v => List.ofFn fun j : Fin b => (p v s i).reverse[j.val]?

variable (B m b : ℕ) (input : Feed G σ E)

def snapAt (t j : ℕ) :=
  if date B m < t then saveAt (bank (before B b input (date B m)) j) s i else none

def cell (t j : ℕ) : Site σ E :=
  .inr (some ((marks G b)[j]?.getD default,bank (before B b input t) j,snapAt s i B m b input t j))

def lineAt (t : ℕ) :=
  .inl (control B m t) :: ((List.range (span G b)).map (cell s i B m b input t) ++ [pad])

theorem started : lineAt s i B m b input 0 = layout σ E G b := by
  rw [lineAt,Refresh.start,layout]
  congr 2
  refine List.ext_getElem (by simp) ?_
  intro j _ hj
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  have hj' : j < (marks G b).length := by simpa using hj
  have same : bank (before B b input 0) j = fun _ _ => ((none,none),none,none) := by
    funext s i
    have hit : j < span G b := by simpa using hj'
    simp [bank,before,fresh,Shuttle.quiet,hit]
  simp [cell,same,snapAt,empty,List.getElem?_eq_getElem hj']

theorem stable {t : ℕ} (past : date B m < t) :
    (lineAt s i B m b input t).map display = (lineAt s i B m b input (date B m+1)).map display := by
  simp only [lineAt,List.map_cons,display,List.map_append,List.map_map]
  congr 2
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,cell,snapAt,ite_eq_left past,ite_eq_left (Nat.lt_succ_self _)]
  cases (marks G b)[j]?.getD default <;> rfl

private def retrieve : Mark × Cursor.Data σ E → Option (Option E)
  | (.data _,d) => some (d s i)
  | _ => none

private theorem retrieve_eq (p : Page σ E) :
    ((marks G b).zip (storeAt G b p)).filterMap (retrieve s i) = result s i G b p := by
  let f := fun v => image v G b p (fun _ _ _ _ => none : Sample G σ E)
  let combine (a : Tag (Files σ E) × Cursor.Data σ E) : Mark × Cursor.Data σ E :=
    (match a.1 with
    | .gap => .gap
    | .entry => .entry
    | .data first => .data first
    | .tap first bit _ => .tap first bit (fun _ _ => none),a.2)
  have eq : (marks G b).zip (storeAt G b p) = ((Fan.prefixes G).flatMap f).map combine := by
    symm
    apply List.zip_of_prod
    · simp only [List.map_flatMap,f,image,row_map,marks,tags,Cursor.tape]
      rfl
    simp only [List.map_map,storeAt,Cursor.tape,f]
    rfl
  rw [eq,List.filterMap_map,List.filterMap_flatMap,result]
  apply List.flatMap_congr
  intro v _
  let op := retrieve s i ∘ combine
  have gaps (n : ℕ) :
      (List.replicate n (Tag.gap,fun _ _ => none)).filterMap op = [] := by
    induction n <;> simp_all [List.replicate_succ,op,retrieve,combine]
  have taps (l : List (Fin G)) :
      (l.flatMap fun j => List.replicate (v.length+1) (.gap,fun _ _ => none) ++
        [(site v G (fun _ _ _ _ => none) j,fun _ _ => none)]).filterMap op = [] := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons,List.filterMap_append,List.filterMap_append,gaps,ih]
      rfl
  rw [show f v = image v G b p _ from rfl,image,row,List.filterMap_append,List.filterMap_cons,
    taps,List.ofFn_eq_map,List.ofFn_eq_map,List.filterMap_map]
  change List.filterMap (fun j : Fin b => some (p v s i).reverse[j.val]?) (List.finRange b) = _
  simp

variable {B}

theorem printed (pos : 0 < B) (enough : work G b < B) {t : ℕ} (past : date B m < t) :
    (lineAt s i B m b input t).filterMap display =
      result s i G b (page b input (m/B+1)) := by
  let p := page b input (m/B+1)
  have h : Holds (before B b input (date B m)) (storeAt G b p) := ready b input pos enough _
  let tag (j : ℕ) := ((marks G b)[j]?.getD default,saveAt (bank (before B b input (date B m)) j))
  have eq : (List.range (span G b)).map tag = (marks G b).zip (storeAt G b p) := by
    have len : (storeAt G b p).length = span G b := by simp [storeAt,span_eq]
    refine List.ext_getElem (by simp [len]) ?_
    intro j hj _
    have lt : j < span G b := by simpa using hj
    rw [List.getElem_map,List.getElem_range,List.getElem_zip]
    refine Prod.ext (by simp [tag,List.getElem?_eq_getElem (by simpa : j < (marks G b).length)]) ?_
    funext sign slot
    have now := congrArg (fun x => x[j]?) (h.contents sign slot)
    have here : j < (before B b input (date B m) sign slot).length := by rw [length];exact lt
    simp only [List.getElem?_map,List.getElem?_eq_getElem here,
      List.getElem?_eq_getElem (show j < (storeAt G b p).length by omega),Option.map_some,
      Option.some.injEq] at now
    simp only [tag,saveAt,bank,List.getElem?_eq_getElem here,Option.getD_some,now]
  rw [← retrieve_eq s i b p,← eq,List.filterMap_map,lineAt,List.filterMap_cons,
    List.filterMap_append,List.filterMap_map]
  simp only [display,pad,List.filterMap_cons,List.filterMap_nil,List.append_nil]
  apply List.filterMap_congr rfl
  intro j _
  simp only [Function.comp_apply,tag,cell,snapAt,ite_eq_left past]
  cases (marks G b)[j]?.getD default <;> rfl

end CellularAutomata.Advice.Unary.Plate
