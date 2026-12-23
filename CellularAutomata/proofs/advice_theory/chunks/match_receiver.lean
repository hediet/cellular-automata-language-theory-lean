import CellularAutomata.proofs.advice_theory.chunks.frames
import CellularAutomata.proofs.uniform_local.packing.records

/-!
# Joining a tape of trials to a tape of destinations

The broadcast motor sends the trials from right to left. A destination
compares digits in place, with one bit of head state. On equality it
overwrites the data, so the first matching trial wins even for duplicates.
The initial absent letters survive precisely at missing keys.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {β : Type}

def find (s : List (Word Bool × Word β)) (v : Word Bool) : Word β :=
  ((s.find? fun e => e.1 == v).map Prod.snd).getD []

namespace Matching

abbrev Entry (β : Type) := Word Bool × Word β
abbrev Letter (β : Type) := Bool ⊕ β
abbrev Slot (β : Type) := Bool ⊕ Option β
abbrev Tape (β : Type) := Receiver.Tape (Letter β) (Slot β)

def payload (e : Entry β) : Word (Letter β) := e.1.map Sum.inl ++ e.2.map Sum.inr

def cells (v : Word Bool) (y : Word (Option β)) : Word (Slot β) :=
  v.map Sum.inl ++ y.map Sum.inr

private def pad (L : ℕ) (w : Word β) := w.map some ++ List.replicate (L-w.length) none

private def step (same : Bool) : Letter β × Slot β → Bool × Slot β
  | (.inl b,.inl c) => (same && decide (b = c),.inl c)
  | (.inr a,.inr x) => (same,.inr (if same then some a else x))
  | (_,x) => (same,x)

def reader : Receiver (Letter β) (Slot β) Bool := ⟨true,step⟩

private theorem compare (same : Bool) (u v : Word Bool) (len : u.length = v.length) :
    sweep (step (β := β)) same ((u.map Sum.inl).zip (v.map Sum.inl)) =
      (same && decide (u = v),v.map Sum.inl) := by
  induction u generalizing same v with
  | nil => cases v <;> simp_all [sweep]
  | cons b u ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      simp only [List.length_cons,Nat.succ_inj] at len
      simp [sweep,step,ih _ _ len,Bool.and_assoc]

private theorem write (same : Bool) (w : Word β) (y : Word (Option β)) (len : w.length = y.length) :
    (sweep step same ((w.map Sum.inr).zip (y.map Sum.inr))).2 =
      (if same then w.map some else y).map Sum.inr := by
  induction w generalizing y with
  | nil => cases y <;> simp_all [sweep]
  | cons a w ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      simp only [List.length_cons,Nat.succ_inj] at len
      cases same <;> simp [sweep,step,ih y len]

private theorem receive (e : Entry β) (v : Word Bool) (y : Word (Option β))
    (key : e.1.length = v.length) (data : e.2.length = y.length) :
    reader.receive (payload e) (cells v y) = cells v (if e.1 = v then e.2.map some else y) := by
  rw [Receiver.receive,payload,cells,List.zip_append (by simp [key]),sweep_append]
  simp only [reader,compare _ _ _ key,Bool.true_and,write _ _ _ data,decide_eq_true_eq,cells]

variable {s : List (Entry β)} {G L : ℕ}
    (size : ∀ e ∈ s, e.1.length = G ∧ e.2.length = L)

include size in
private theorem width (v : Word Bool) : (pad L (find s v)).length = L := by
  have le : (find s v).length ≤ L := by
    unfold find
    cases h : s.find? (fun e => e.1 == v) with
    | none => exact Nat.zero_le _
    | some e => exact (size e (List.mem_of_find?_eq_some h)).2.le
  simp [pad,Nat.add_sub_of_le le]

include size in
private theorem deliver (v : Word Bool) (len : v.length = G) :
    (s.map payload).foldr reader.receive (cells v (List.replicate L none)) =
      cells v (pad L (find s v)) := by
  induction s with
  | nil => simp [pad,find]
  | cons e s ih =>
    have tail := fun a ha => size a (List.mem_cons_of_mem e ha)
    obtain ⟨key,data⟩ := size e (by simp)
    rw [List.map_cons,List.foldr_cons,ih tail,receive _ _ _ (key.trans len.symm)
      (data.trans (width tail v).symm)]
    by_cases eq : e.1 = v <;> simp [find,eq,pad,data]

def register (x : Slot β) : Tape β := (none,some (some (x,.inl false)))

def target (L : ℕ) (v : Word Bool) : Word (Tape β) :=
  (none,some none) :: (cells v (List.replicate L none)).map register

def sources (s : List (Entry β)) : Word (Tape β) :=
  ((s.map payload).flatMap Receiver.tokens).map fun t => (some t,none)

def layout (s : List (Entry β)) (L : ℕ) (vs : List (Word Bool)) :=
  sources s ++ vs.flatMap (target (β := β) L)

private def image (s : List (Entry β)) (L : ℕ) (vs : List (Word Bool)) :
    Word (Receiver.Display (Slot β)) :=
  (sources s).map (fun _ => none) ++
    vs.flatMap fun v => (Receiver.frame (cells v (pad L (find s v)))).map some

private theorem loaded (vs : List (Word Bool)) :
    (layout s L vs).filterMap Prod.fst = (s.map payload).flatMap Receiver.tokens := by
  simp [layout,sources,target,register,List.filterMap_flatMap,List.filterMap_map]

private def scratch (x : Word (Slot β)) : Word (Letter β) := x.map fun _ => .inl false

private theorem targets (vs : List (Word Bool)) :
    (layout s L vs).filterMap Prod.snd =
      vs.flatMap fun v =>
        let x := cells (β := β) v (List.replicate L none)
        Receiver.block x (scratch x) := by
  have zip (x : Word (Slot β)) : x.zip (scratch x) = x.map (·,.inl false) := by
    simpa [scratch] using (List.zip_map' (l := x) (f := id) (g := fun _ => (.inl false : Letter β)))
  simp [layout,sources,target,register,List.filterMap_flatMap,List.filterMap_map,Function.comp_def,
    Receiver.block,zip,List.map_map]

include size in
private theorem mask (vs : List (Word Bool)) :
    (image s L vs).map Option.isSome = (layout s L vs).map Broadcast.active := by
  rw [image,layout,List.map_append,List.map_append]
  congr 1
  · simp [sources,List.map_map,Function.comp_def,Broadcast.active]
  rw [List.map_flatMap,List.map_flatMap]
  refine List.flatMap_congr fun v _ => ?_
  simp [target,register,Receiver.frame,List.map_map,Function.comp_def,Broadcast.active,
    List.map_const',cells,width size]

def read : Option (Slot β) → Option (Option β)
  | none => some none
  | some (.inr (some a)) => some (some a)
  | _ => none

private theorem unpack (v : Word Bool) (w : Word β) :
    (Receiver.frame (cells v (pad L w))).filterMap read = none :: w.map some := by
  simp [Receiver.frame,cells,pad,List.filterMap_map,List.map_map,Function.comp_def,read]

private theorem active (vs : List (Word Bool)) :
    (image s L vs).filterMap id =
      vs.flatMap fun v => Receiver.frame (cells v (pad L (find s v))) := by
  simp [image,List.filterMap_flatMap,List.filterMap_map]

private theorem compact (vs : List (Word Bool)) :
    (((image s L vs).filterMap id).filterMap read ++ [none]).drop 1 =
      vs.flatMap (enclose ∘ find s) := by
  have shift : (vs.flatMap fun v => none :: (find s v).map some) ++ [none] =
      none :: vs.flatMap (enclose ∘ find s) := by
    induction vs <;> simp_all [enclose,List.append_assoc]
  rw [active,List.filterMap_flatMap]
  simp only [unpack,shift,List.drop_succ_cons,List.drop_zero]

include size in
theorem run (vs : List (Word Bool)) (keys : ∀ v ∈ vs, v.length = G) :
    let t := layout s L vs
    ∃ u : Word (Tape β),
      reader.circuit.motor.tick^[(2*t.length+1)*t.length] (Receiver.ready t) = Shuttle.quiet u ∧
      ((((u.map Receiver.showCell).filterMap id).filterMap read) ++ [none]).drop 1 =
        vs.flatMap (enclose ∘ find s) := by
  let x (v : Word Bool) := cells (β := β) v (List.replicate L none)
  let y (v : Word Bool) := cells v (pad L (find s v))
  have lengths (v) (hv : v ∈ vs) :
      (scratch (x v)).length = (x v).length ∧ ∀ w ∈ s.map payload, w.length = (x v).length := by
    refine ⟨by simp [scratch],?_⟩
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    simp [payload,x,cells,keys v hv,(size e he).1,(size e he).2]
  obtain ⟨u,done,out⟩ := reader.records (layout s L vs) (s.map payload) (loaded vs) vs
    x (scratch ∘ x) y (targets vs) lengths (fun v hv => deliver size v (keys v hv))
    _ (mask size vs) (active vs) _ le_rfl
  exact ⟨u,done,by rw [out]; exact compact vs⟩

include size in
theorem length (vs : List (Word Bool)) (keys : ∀ v ∈ vs, v.length = G) :
    (layout s L vs).length = s.length*(G+L) + vs.length*(G+L+1) := by
  rw [layout,List.length_append,sources,List.length_map,List.length_flatMap,
    List.map_map,List.length_flatMap]
  have a := List.map_congr_left (l := s)
    (f := List.length ∘ Receiver.tokens ∘ payload) (g := fun _ => G+L)
    (fun e he => by simp [payload,(size e he).1,(size e he).2])
  have b := List.map_congr_left (l := vs)
    (f := List.length ∘ target (β := β) L) (g := fun _ => G+L+1)
    (fun v hv => by simp [target,cells,keys v hv])
  simp only [Function.comp_def] at a b ⊢
  rw [a,b]
  simp [List.map_const']

end Matching
end CellularAutomata.Advice.Unary
