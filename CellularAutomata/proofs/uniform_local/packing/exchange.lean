import CellularAutomata.proofs.uniform_local.packing.broadcast

/-!
# Aligned delivery to many records

Each destination has a delimiter and a staging track. Inject the
same letter after each delimiter and shift staging one place right.
When the first letter of a source arrives, run the receiver on the
newly written symbols. No address, width or offset is a head state.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

structure Receiver (A X Q : Type) where
  init : Q
  step : Q → A × X → Q × X

namespace Receiver

variable {A X Q : Type} (P : Receiver A X Q)

abbrev Symbol (A X : Type) := Option (X × A)
abbrev Tape (A X : Type) := Broadcast.Cell (Bool × A) (Symbol A X)

def tokens : Word A → Word (Bool × A)
  | [] => []
  | a :: u => (true,a) :: u.map (false,·)

@[simp] theorem tokens_length (w : Word A) : (tokens w).length = w.length := by
  cases w <;> simp [tokens]

def circuit : Broadcast (Bool × A) (Symbol A X) (A × Q) where
  start t := (t.2,P.init)
  write t s x :=
    match x with
    | none => ((t.2,P.init),none)
    | some (y,a) =>
      let d := if t.1 then P.step s.2 (s.1,y) else (s.2,y)
      ((a,d.1),some (d.2,s.1))

def receive (w : Word A) (x : Word X) := (sweep P.step P.init (w.zip x)).2

def Loaded (i : ℕ) (x : Word X) (v : Word A) (t : Word (Symbol A X)) :=
  v.length = x.length ∧ ∃ p r, p.length = i ∧ t = p ++ none :: (x.zip v).map some ++ r

def Holds (i : ℕ) (x : Word X) (t : Word (Symbol A X)) := ∃ v, Loaded i x v t

private def change (last : Bool) (q : Q) (v : Word A) (x : Word X) :=
  if last then (sweep P.step q (v.zip x)).2 else x

private theorem shift (last : Bool) (b : A) (q : Q) (a : A) (x : Word X) (v : Word A)
    (len : v.length = x.length) :
    let z := (a :: v).take x.length
    (sweep (P.circuit.write (last,b)) (a,q) ((x.zip v).map some)).2 =
      ((P.change last q z x).zip z).map some := by
  induction x generalizing q a v with
  | nil => simp [sweep]
  | cons y x ih =>
    obtain _|⟨c,v⟩ := v
    · simp at len
    rw [List.length_cons,List.length_cons,Nat.succ_inj] at len
    cases last
    · simpa [sweep,circuit,change] using ih q c v len
    simpa [sweep,circuit,change] using ih (P.step q (a,y)).1 c v len

variable {i : ℕ} {x : Word X} {v : Word A} {t : Word (Symbol A X)}

private theorem inject (h : Loaded i x v t) (last : Bool) (a : A) :
    let z := (a :: v).take x.length
    Loaded i (P.change last P.init z x) z (P.circuit.send (last,a) t) := by
  obtain ⟨len,p,r,idx,rfl⟩ := h
  dsimp only
  refine ⟨by cases last <;> simp [change,len],?_⟩
  rw [Broadcast.send,List.append_assoc]
  have reset (s) : P.circuit.write (last,a) s none = ((a,P.init),none) := rfl
  simp only [sweep_append,List.cons_append,sweep,reset,P.shift last a P.init a x v len]
  refine ⟨_,_,?_,(List.append_assoc _ (none :: _) _).symm⟩
  simpa using idx

private theorem stage (h : Loaded i x v t) (u : Word A) :
    Loaded i x ((u ++ v).take x.length) ((u.map (false,·)).foldr P.circuit.send t) := by
  induction u with
  | nil =>
    rw [List.nil_append,List.take_of_length_le h.1.le]
    exact h
  | cons a u ih =>
    have put := P.inject ih false a
    have eq : (a :: (u ++ v).take x.length).take x.length =
        (a :: u ++ v).take x.length := by
      cases x <;> simp [List.take_take]
    dsimp only at put
    rw [eq] at put
    exact put

theorem packet (h : Holds i x t) {w : Word A} (len : w.length = x.length) :
    Holds i (P.receive w x) ((tokens w).foldr P.circuit.send t) := by
  obtain ⟨v,load⟩ := h
  cases w with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero len.symm
    exact ⟨v,load⟩
  | cons a u =>
    have put := P.inject (P.stage load u) true a
    have eq : (a :: (u ++ v).take x.length).take x.length = a :: u := by
      rw [← len,List.length_cons,List.take_succ_cons,List.take_take,min_eq_left (by omega),
        List.take_left]
    dsimp only at put
    rw [eq] at put
    exact ⟨_,put⟩

theorem all (h : Holds i x t) {s : List (Word A)} (len : ∀ w ∈ s, w.length = x.length) :
    Holds i (s.foldr P.receive x) ((s.flatMap tokens).foldr P.circuit.send t) ∧
    (s.foldr P.receive x).length = x.length := by
  induction s with
  | nil => exact ⟨h,rfl⟩
  | cons w s ih =>
    obtain ⟨load,size⟩ := ih fun a ha => len a (by simp [ha])
    have full := len w (by simp)
    rw [List.flatMap_cons,List.foldr_append,List.foldr_cons]
    exact ⟨P.packet load (full.trans size.symm),by simp [receive,size,full]⟩

def ready (t : Word (Tape A X)) :=
  Shuttle.west (some none) (L := Option (Bool × A)) (R := (Bool × A) × A × Q) t

theorem execute (t : Word (Tape A X)) (s : List (Word A))
    (src : t.filterMap Prod.fst = s.flatMap tokens) :
    ∃ (k : ℕ) (v : Word (Tape A X)), k ≤ (2*t.length+1)*t.length ∧
      P.circuit.motor.tick^[k] (ready t) = Shuttle.quiet v ∧ v.length = t.length ∧
      ∀ i x, Holds i x (t.filterMap Prod.snd) → (∀ w ∈ s, w.length = x.length) →
        Holds i (s.foldr P.receive x) (v.filterMap Prod.snd) := by
  obtain ⟨v,done,len,_,out⟩ := P.circuit.run t
  refine ⟨_,v,Broadcast.budget t,done,len,fun i x h size => ?_⟩
  rw [out,src]
  exact (P.all h size).1

def frame (x : Word X) : Word (Option X) := none :: x.map some

def read (t : Word (Tape A X)) :=
  (t.filterMap Prod.snd).map (Option.map Prod.fst)

theorem last {w : Word (Tape A X)} (h : Holds i x (w.filterMap Prod.snd)) :
    ((read w).drop i).take (x.length+1) = frame x := by
  obtain ⟨v,len,p,r,rfl,eq⟩ := h
  have first : (((x.zip v).map some).map (Option.map Prod.fst)) = x.map some := by
    rw [List.map_map,show (Option.map Prod.fst ∘ some : X × A → Option X) = some ∘ Prod.fst
      from rfl,← List.map_map,List.map_fst_zip len.ge]
  rw [read,eq,List.append_assoc,List.map_append,
    ← show (p.map (Option.map Prod.fst)).length = p.length by simp,
    List.drop_left,List.map_append,List.map_cons]
  rw [first]
  exact List.take_left' (by simp)

theorem process (t : Word (Tape A X)) (s : List (Word A))
    (src : t.filterMap Prod.fst = s.flatMap tokens) (k : ℕ)
    (enough : (2*t.length+1)*t.length ≤ k) :
    ∃ v : Word (Tape A X), P.circuit.motor.tick^[k] (ready t) = Shuttle.quiet v ∧
      v.map Broadcast.active = t.map Broadcast.active ∧
      ∀ i x, Holds i x (t.filterMap Prod.snd) → (∀ w ∈ s, w.length = x.length) →
        ((read v).drop i).take (x.length+1) = frame (s.foldr P.receive x) := by
  obtain ⟨j,v,le,done,_,out⟩ := P.execute t s src
  refine ⟨v,?_,P.circuit.positions done,fun i x h len => ?_⟩
  · rw [← Nat.sub_add_cancel (le.trans enough),Function.iterate_add_apply,done,
      Function.iterate_fixed (Shuttle.stopped ..)]
  have eq := last (out i x h len)
  rwa [(P.all h len).2] at eq

end Receiver
end CellularAutomata.UniformLocal.Pace.Packing
