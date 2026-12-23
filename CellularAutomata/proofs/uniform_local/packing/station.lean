import CellularAutomata.proofs.uniform_local.packing.columns
import CellularAutomata.proofs.uniform_local.packing.epochs

/-!
# Reading an epoch at a station of the address fan

The column alphabet has one optional bit, not a number bounded by the
group depth. At a reset keep the incoming summary for the reader and
give the next epoch a fresh origin. The slot selected by a copy may
lie on either side of the origin.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Station

open Motion (move)
open Flat (near)

variable {α β E : Type} (C : CellAutomaton (Option β) (Option E))
    (T : Table (Option α) (Option β))

abbrev Mark (α : Type) := α × Option Bool
abbrev Hint (σ : Type) := Bool × Bool × σ
abbrev File (σ E : Type) := σ → Option (Hint σ × Option E)
abbrev Data := T.Cell C.Q × File T.Slot E × File T.Slot E

def new (tag : Option Bool) (pos : Bool) : File T.Slot E :=
  fun i => tag.map fun a => ((a,pos,i),none)

def copy (l m r : Data C T) : File T.Slot E := fun i =>
  let row := near l m r
  let u := (T.step fun d => (row d).1.1).2 i
  let cmd := follow C (fun k => (row k.1).1.2 k.2) u
  cmd.1.bind fun j => ((row j.1).2.1 j.2).map fun a => (a.1,cmd.2.getLast?.or a.2)

def processor : Column (Mark α) Bool (Data C T) where
  init x root :=
    let start (pos : Bool) : Data C T :=
      let file := new T x.2 pos
      ((T.compile C).embed (if pos then some x.1 else none),file,file)
    (start true,start root)
  tick x reset _ pos l m r :=
    let done := copy C T l m r
    ((T.compile C).δ l.1 m.1 r.1,if reset then new T x.2 pos else done,done)

variable (x : Word α) (n G B : ℕ) (bit : Fin G → Bool)

def ink (j : ℕ) :=
  if h : n ≤ j+G ∧ j < n then some (bit ⟨n-(j+1),by omega⟩) else none

def marked : Word (Mark α) :=
  List.ofFn fun j : Fin x.length => (x[j.val],ink n G bit j.val)

@[simp] theorem marked_length : (marked x n G bit).length = x.length := List.length_ofFn

def pulse (t : ℕ) := decide (t%B = 0)

def project (z : Address T.Slot G) : Hint T.Slot := (bit z.1,z.2)

private def tag (t : ℕ) (p : ℤ) (i : T.Slot) :=
  (stamp n G t p i).map (project T G bit)

private def partialFile (t r : ℕ) (p : ℤ) : File T.Slot E :=
  summary C T x (t-r) (tag T n G bit (t-r)) r p

private def track : Trace (Config (Data C T)) := fun t p =>
  ((T.compile C).nextt x t p,partialFile C T x n G bit t (t%B) p,
    partialFile C T x n G bit t (if t = 0 then 0 else (t-1)%B+1) p)

private theorem fresh (t : ℕ) (p : ℤ) :
    partialFile C T x n G bit t 0 p = new T (ink n G bit (t+p.natAbs)) (decide (0 ≤ p)) := by
  funext i
  simp only [partialFile,Nat.sub_zero,summary,tag,stamp,new,ink]
  split <;> rfl

private theorem prior (t : ℕ) (p : ℤ) :
    let s := track C T x n G B bit t
    copy C T (s (p-1)) (s p) (s (p+1)) =
      partialFile C T x n G bit (t+1) (t%B+1) p := by
  let s := track C T x n G B bit t
  have row : near (s (p-1)) (s p) (s (p+1)) = fun d => s (p+move d) := by
    funext d
    fin_cases d <;> simp [near,move,sub_eq_add_neg]
  funext i
  dsimp only [copy]
  rw [row]
  have le := Nat.mod_le t B
  simp only [partialFile,Nat.succ_sub_succ_eq_sub,summary,Nat.sub_add_cancel le,inspect,s,track]

private theorem realized (pos : 0 < B) :
    (processor C T).Realizes (pulse B) (track C T x n G B bit) (marked x n G bit) := by
  intro j inside
  have fit : j < x.length := by simpa using inside
  have atSite : (marked x n G bit)[j] = (x[j],ink n G bit j) := by
    simp [marked]
  rw [atSite]
  constructor
  · have left : word_to_config x (-↑j) = if j = 0 then some x[j] else none := by
      by_cases zero : j = 0
      · subst j; simp [word_to_config,fit]
      simp [word_to_config,zero]
    simp [processor,track,fresh,CellAutomaton.embed_config_apply,left,
      show word_to_config x (↑j) = some x[j] by simp [word_to_config,fit]]
  intro t p eq
  simp only [processor,pulse,prior,decide_eq_true_eq]
  simp only [track,CellAutomaton.nextt_succ,
    CellAutomaton.next_apply,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  split
  next reset => rw [reset,fresh,eq]
  next stay =>
    have change : (t+1)%B = t%B+1 := by
      rw [← Nat.mod_add_mod t B 1] at stay ⊢
      have := Nat.mod_lt t pos
      rcases (show t%B+1 ≤ B from this).eq_or_lt with e|lt
      · rw [e,Nat.mod_self] at stay; contradiction
      exact Nat.mod_eq_of_lt lt
    rw [change]

def read (pos : Bool) (i : T.Slot) (r : Column.Row (Data C T)) :=
  r.bind fun z => (if pos then z.2.1 else z.2.2).2.2 i

def side (m t : ℕ) (pos : Bool) : ℤ :=
  let d := (m:ℤ)-1-t
  if pos then d else -d

theorem flags (pos : 0 < B) (t : ℕ) :
    let bus := (processor C T).pipe.scan (Column.empty (pulse B)) (marked x n G bit)
    (bus t).1 = pulse B t ∧ ((bus t).2.1.isSome = true ↔ t < x.length) := by
  rw [Column.scan (realized C T x n G B bit pos),marked_length]
  simp [Column.bus,Column.slice]

theorem completed (pos : 0 < B) (k : ℕ) (live : (k+1)*B < x.length)
    (sign : Bool) (i : T.Slot) :
    let bus := (processor C T).pipe.scan (Column.empty (pulse B)) (marked x n G bit)
    let p := side x.length ((k+1)*B) sign
    read C T sign i (bus ((k+1)*B)).2.1 =
      (summary C T x (k*B) (stamp n G (k*B)) B p i).map
        (fun v => (project T G bit v.1,v.2)) := by
  dsimp only
  rw [Column.scan (realized C T x n G B bit pos),marked_length]
  have len : ((k+1)*B-1)%B+1 = B := by
    rw [Nat.succ_mul,show k*B+B-1 = B*k+(B-1) by rw [Nat.mul_comm k];omega,
      Nat.mul_add_mod,Nat.mod_eq_of_lt (show B-1 < B by omega)]
    omega
  have nz : (k+1)*B ≠ 0 := by positivity
  have sub : (k+1)*B-B = k*B := by rw [Nat.succ_mul,Nat.add_sub_cancel]
  have eq := summary_map C T x (k*B) (stamp n G (k*B)) (project T G bit) B
    (side x.length ((k+1)*B) sign) i
  rw [← eq]
  cases sign <;> simp only [Column.bus,Column.slice,read,ite_eq_left live,Option.bind_some,
    Bool.false_eq_true,ite_false,ite_true,track,ite_eq_right nz,len,partialFile,sub] <;> rfl

end CellularAutomata.UniformLocal.Pace.Packing.Station
