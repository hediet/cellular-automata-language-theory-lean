import CellularAutomata.proofs.advice_theory.chunks.narrow
import Mathlib.Tactic.DeriveFintype

/-!
# A binary width-three reader with a fixed output rule

For `q = r+11`, use `q` bits per header letter, then a single one.
The rest contains a copy of the graph certificate in triples `1ab`,
followed by filler. Its first zero ends the certificate. Emit `b` for
each triple, a final one, then two or three zeros per filler bit.
The final one distinguishes trailing zeros of the answer from padding.

Only the guard depends on the given advice. It checks the header
against the certificate, the overall size and the expansion length.
All-zero answers take the blank branch so that the delimiter cannot
make a blank answer look live. The order of the remaining filler is immaterial.
-/

namespace CellularAutomata.Chunks.BinaryGuard

open CellAutomaton MenuTests

abbrev Bits := Word Bool
abbrev Pair := Bool × Bool

def block (r : ℕ) (a : Bool) : Bits :=
  [false,a] ++ List.replicate (r+8) false ++ [true]

def front (r : ℕ) (w : Bits) := w.flatMap (block r)

def header (r : ℕ) (w : Bits) := front r w ++ [true]

def size (r n : ℕ) := (2*r+21)*n+1

def padded (r : ℕ) (v : Bits) := v ++ true :: List.replicate (2*(r+10)*v.length) false

@[simp] theorem block_length (r a) : (block r a).length = r+11 := by simp [block]

@[simp] theorem front_length (r w) : (front r w).length = (r+11)*w.length := by
  simp [front,List.length_flatMap,List.map_const',Nat.mul_comm]

@[simp] theorem header_length (r w) : (header r w).length = (r+11)*w.length+1 := by
  simp [header]

private inductive State
  | ready | bit | skip | check | fst | snd (a : Bool) | fill
  deriving DecidableEq, Fintype, Inhabited

private inductive Event
  | head (b : Bool) | more | pair (x : Pair) | stop | pad (b : Bool)
  deriving DecidableEq, Fintype, Inhabited

private def step : State → Bool → State × Event
  | .ready,false => (.bit,.head false)
  | .ready,true => (.check,.head true)
  | .bit,a => (.skip,.head a)
  | .skip,b => (if b then .ready else .skip,.head b)
  | .check,true => (.fst,.more)
  | .check,false => (.fill,.stop)
  | .fst,a => (.snd a,.more)
  | .snd a,b => (.check,.pair (a,b))
  | .fill,b => (.fill,.pad b)

private def scan (s : State) : Bits → Word Event
  | [] => []
  | b :: v => (step s b).2 :: scan (step s b).1 v

private def log := scan .ready

private theorem trace_scan {X : Type} [Alphabet X] (report : State → Bool → X)
    (run : State → Bits → Word X) (nil : ∀ s, run s [] = [])
    (cons : ∀ s b v, run s (b :: v) = report s b :: run (step s b).1 v) :
    ∃ T : TwoStageAdvice Bool X, T.advice.f = run .ready := by
  let next := fun (q : State × X) b => ((step q.1 b).1,report q.1 b)
  let start := (State.ready,(default : X))
  obtain ⟨C,hit⟩ := trace_of_tests (fun v : Bits => (v.foldl next start).2)
    (fun x => Test.fold next start (·.2 = x))
  have snoc (q : State × X) (p : Bits) (a : Bool) :
      run q.1 (p ++ [a]) = run q.1 p ++ [((p ++ [a]).foldl next q).2] := by
    induction p generalizing q with
    | nil => simp [cons,nil,next]
    | cons b p ih =>
      rw [List.cons_append,cons,cons,List.cons_append]
      exact congrArg (report q.1 b :: ·) (ih (next q b))
  refine ⟨ca_to_two_stage C,?_⟩
  rw [ca_to_two_stage_spec]
  funext w
  induction w using List.reverseRecOn with
  | nil => rw [nil];rfl
  | append_singleton p a ih =>
    have h : C.trace (p ++ [a]) p.length = ((p ++ [a]).foldl next start).2 := by
      simpa using hit (p ++ [a])
    rw [C.trace_rt_snoc,ih,h]
    exact (snoc start p a).symm

private theorem trace : ∃ T : TwoStageAdvice Bool Event, T.advice.f = log :=
  trace_scan (fun s b => (step s b).2) scan (fun _ => rfl) (fun _ _ _ => rfl)

private abbrev Token := Retiming.Token Bool Bool

private def mark : State → Bool → Option Token
  | .ready,false => none
  | .ready,true => some (.inr (.inr true))
  | .bit,b => some (.inl (some b))
  | .skip,_ => some (.inl none)
  | _,_ => some (.inr (.inr false))

private def parse (s : State) : Bits → Word (Option Token)
  | [] => []
  | b :: v => mark s b :: parse (step s b).1 v

/-- Erase just the block starts. The remaining cells form a spaced
header, then a delimiter token and one padding token per suffix bit. -/
theorem parse_header :
    ∃ T : TwoStageAdvice Bool (Option (Retiming.Token Bool Bool)), ∀ r w v,
      (T.advice (header r w ++ v)).flatMap Option.toList =
        Retiming.front (r+6) w ++
          ((Sum.inr true :: List.replicate v.length (Sum.inr false)).map Sum.inr) := by
  obtain ⟨T,eq⟩ := trace_scan mark parse (fun _ => rfl) (fun _ _ _ => rfl)
  refine ⟨T,fun r w v => ?_⟩
  have tail (u : Bits) (s : State) (h : s ≠ .ready ∧ s ≠ .bit ∧ s ≠ .skip) :
      (parse s u).flatMap Option.toList =
        List.replicate u.length (Sum.inr (Sum.inr false)) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih =>
      have t := ih (step s a).1 (by cases s <;> cases a <;> simp_all [step])
      rw [parse,List.flatMap_cons,t,List.length_cons,List.replicate_succ]
      cases s <;> simp_all [mark]
  have skip (n : ℕ) (t : Bits) :
      (parse .skip (List.replicate n false ++ true :: t)).flatMap Option.toList =
        List.replicate (n+1) (.inl none) ++ (parse .ready t).flatMap Option.toList := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ]
      exact congrArg (Sum.inl none :: ·) ih
  rw [eq]
  induction w with
  | nil =>
    simp only [header,front,List.flatMap_nil,List.nil_append,List.singleton_append,
      parse,step,mark,List.flatMap_cons,tail v .check (by decide),Option.toList_some,
      List.singleton_append,List.map_cons,List.map_replicate]
    rfl
  | cons a w ih =>
    have first : header r (a :: w) = block r a ++ header r w := by simp [header,front]
    rw [first,block,show a::w = [a] ++ w from rfl,Retiming.front_append,
      Retiming.front_singleton]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact congrArg (Sum.inl (some a) :: ·) ((skip (r+8) _).trans (by rw [ih]))

private def raw : Event → Bits
  | .head b => [b]
  | _ => []

private def data : Event → Word Pair
  | .pair x => [x]
  | _ => []

private def emit : Event → Bits
  | .pair x => [x.2]
  | .stop => [true,false,false]
  | .pad b => if b then [false,false,false] else [false,false]
  | _ => []

private theorem shape (s : State) (v : Bits) :
    let t := scan s v
    t.flatMap raw <+: v ∧
    (s ≠ .ready → s ≠ .bit → s ≠ .skip → t.flatMap raw = []) ∧
    (s = .fill → t.flatMap data = [] ∧ ∃ n, t.flatMap emit = List.replicate n false) ∧
    (s ≠ .fill → t.flatMap emit = (t.flatMap data).map Prod.snd ∨
      ∃ n, t.flatMap emit = (t.flatMap data).map Prod.snd ++ true :: List.replicate n false) := by
  induction v generalizing s with
  | nil => simp [scan]
  | cons b w ih =>
    obtain ⟨pre,late,fill,out⟩ := ih (step s b).1
    cases s with
    | ready | bit | skip =>
      cases b <;> simp [scan,step,raw,emit,data] at pre out ⊢ <;> exact ⟨pre,out⟩
    | fst | snd =>
      specialize late (by simp [step]) (by simp [step]) (by simp [step])
      specialize out (by simp [step])
      simp only [step] at late out
      simp [scan,step,raw,emit,data,late,out]
    | check =>
      cases b with
      | true =>
        specialize late (by decide) (by decide) (by decide)
        specialize out (by decide)
        simp only [step] at late out
        simp [scan,step,raw,emit,data,late,out]
      | false =>
        obtain ⟨empty,k,hk⟩ := fill rfl
        specialize late (by decide) (by decide) (by decide)
        simp only [step] at late empty hk
        simp [scan,step,raw,emit,data,late,empty,hk]
        exact ⟨k+2,rfl⟩
    | fill =>
      obtain ⟨empty,k,hk⟩ := fill rfl
      specialize late (by simp [step]) (by simp [step]) (by simp [step])
      simp only [step] at late empty hk
      simp [scan,step,raw,emit,data,late,empty,hk]
      cases b
      · exact ⟨k+2,rfl⟩
      · exact ⟨k+3,rfl⟩

variable {A : Advice Bool Bool} {r : ℕ}

private def ok (r : ℕ) (A : Advice Bool Bool) (t : Word Event) :=
  let z := t.flatMap data
  (z ∈ A.graph_language ∧ z.map Prod.snd ≠ List.replicate z.length false) ∧
    t.flatMap raw = header r (z.map Prod.fst) ∧
    t.length = size r z.length ∧ (t.flatMap emit).length = t.length

private def guard (r : ℕ) (A : Advice Bool Bool) : Language Bool := {v | ok r A (log v)}

open Classical in
noncomputable def advice (r : ℕ) (A : Advice Bool Bool) : Advice Bool Bool where
  f v := if v ∈ guard r A then (log v).flatMap emit else List.replicate v.length false
  len v := by
    split
    · next h =>
      obtain ⟨T,eq⟩ := trace
      rw [show ((log v).flatMap emit).length = (log v).length from h.2.2.2,← eq,advice_len]
    simp

private theorem guard_rt (graph : A.graph_language ∈ ℒ (CA_rt Pair)) (r : ℕ) :
    guard r A ∈ ℒ (CA_rt Bool) := by
  obtain ⟨T,eq⟩ := trace
  have first : Test fun t => t.flatMap raw = header r ((t.flatMap data).map Prod.fst) := by
    refine (Test.equalAppend (fun e => (data e).flatMap fun x => block r x.1) raw [true]).congr
      fun t => ?_
    simp only [header,front,List.flatMap_map,List.flatMap_assoc,eq_comm]
  have len : Test fun t : Word Event => t.length = size r (t.flatMap data).length := by
    let f := fun _ : Event => [()]
    let g := fun _ : Pair => List.replicate (2*r+21) ()
    refine (Test.equalEnds f (fun e => (data e).flatMap g) [] [()]).congr fun t => ?_
    rw [List.append_nil,← List.flatMap_assoc,← List.map_eq_flatMap,List.map_const']
    have same (z : Word Pair) : z.flatMap g = List.replicate ((2*r+21)*z.length) () := by
      induction z with
      | nil => simp
      | cons x z ih =>
        rw [List.flatMap_cons,ih,List.length_cons,Nat.mul_succ _ z.length,
          add_comm _ (2*r+21),List.replicate_add]
    rw [same,← List.replicate_succ',List.replicate_inj]
    simp [size]
  have live : Test fun z : Word Pair => z.map Prod.snd ≠ List.replicate z.length false := by
    refine (Test.equal (fun x : Pair => [x.2]) (fun _ => [false])).neg.congr fun z => ?_
    rw [← List.map_eq_flatMap,← List.map_eq_flatMap,List.map_const']
  have checked : Test (ok r A) := (((Test.iff_rt.mpr graph).conj live).flatMap data).conj
    (first.conj (len.conj (Test.iff_rt.mpr (Balance.length_rt emit))))
  exact Test.iff_rt.mp ((checked.read (two_stage_is_rt_closed T)).congr (fun v => by rw [eq]))

theorem wide (graph : A.graph_language ∈ ℒ (CA_rt Pair)) (r : ℕ) :
    (advice r A).IsChunkedAt 2 := by
  obtain ⟨T,eq⟩ := trace
  have yes : GuessAt (fun v => (log v).flatMap emit) 2 :=
    ⟨_,_,T,emit,by rintro (_|_|_|_|(_|_)) <;> simp [emit],fun _ => by rw [eq]⟩
  have no : GuessAt (fun v : Bits => List.replicate v.length false) 2 :=
    ⟨_,_,T,fun _ => [false],by simp,fun _ => by
      rw [← List.map_eq_flatMap,List.map_const',advice_len]⟩
  exact yes.branch no (guard_rt graph r)

theorem cases_advice (r : ℕ) (A : Advice Bool Bool) (v : Bits) :
    advice r A v = List.replicate v.length false ∨
    ∃ w, header r w <+: v ∧ v.length = size r w.length ∧
      A w ≠ List.replicate w.length false ∧ advice r A v = padded r (A w) := by
  classical
  by_cases valid : v ∈ guard r A
  · obtain ⟨T,eq⟩ := trace
    have n : (log v).length = v.length := by rw [← eq,advice_len]
    have ⟨⟨graph,live⟩,first,len,balanced⟩ := valid
    let z := (log v).flatMap data
    have proj : z.map Prod.snd = A (z.map Prod.fst) := graph
    obtain ⟨pre,_,_,out⟩ := shape .ready v
    change (log v).flatMap raw <+: v at pre
    rw [first] at pre
    rw [n] at len balanced
    refine .inr ⟨z.map Prod.fst,pre,by rw [List.length_map];exact len,
      by rw [← proj,List.length_map];exact live,?_⟩
    simp only [advice,ite_eq_left valid,padded,← proj,List.length_map]
    have h : (log v).flatMap emit = z.map Prod.snd ∨
        ∃ k, (log v).flatMap emit = z.map Prod.snd ++ true :: List.replicate k false :=
      out (by decide)
    change v.length = size r z.length at len
    rw [size,Nat.add_mul,Nat.mul_assoc] at len
    rcases h with h|⟨k,h⟩
    · rw [h,List.length_map] at balanced;omega
    rw [h,List.length_append,List.length_map,List.length_cons,List.length_replicate] at balanced
    have count : k = 2*(r+10)*z.length := by rw [Nat.mul_assoc,Nat.add_mul];omega
    rw [h,count]
  exact .inl (by simp [advice,valid])

private def triple (x : Pair) := [true,x.1,x.2]

private def tail (r : ℕ) (z : Word Pair) :=
  z.flatMap triple ++ List.replicate ((r+1)*z.length) false ++ List.replicate (6*z.length) true

private theorem scan_header (r : ℕ) (w v : Bits) :
    log (header r w ++ v) = (header r w).map Event.head ++ scan .check v := by
  have skip (n : ℕ) (t : Bits) :
      scan .skip (List.replicate n false ++ true :: t) =
        (List.replicate n false).map Event.head ++ Event.head true :: log t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      exact congrArg (Event.head false :: ·) ih
  induction w with
  | nil => rfl
  | cons a w ih =>
    have first : header r (a :: w) = block r a ++ header r w := by
      simp [header,front]
    rw [first,block,List.map_append,List.map_append,List.map_append]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact congrArg (fun t => Event.head false :: Event.head a :: t) ((skip _ _).trans
      (by rw [ih];rfl))

private def events (x : Pair) := [Event.more,Event.more,Event.pair x]

private theorem scan_pairs (z : Word Pair) (v : Bits) :
    scan .check (z.flatMap triple ++ v) = z.flatMap events ++ scan .check v := by
  induction z with
  | nil => rfl
  | cons x z ih =>
    exact congrArg (fun t => Event.more :: Event.more :: Event.pair x :: t) ih

private theorem fill (a b : ℕ) :
    let v := scan .fill (List.replicate a false ++ List.replicate b true)
    v.flatMap raw = [] ∧ v.flatMap data = [] ∧
      v.flatMap emit = List.replicate (2*a+3*b) false := by
  induction a with
  | zero =>
    induction b with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ b ih =>
      rw [List.replicate_succ,Nat.mul_succ 3]
      exact ⟨ih.1,ih.2.1,congrArg (fun t => false :: false :: false :: t) ih.2.2⟩
  | succ a ih =>
    rw [List.replicate_succ,show 2*(a+1)+3*b = 2*a+3*b+2 by omega]
    exact ⟨ih.1,ih.2.1,congrArg (fun t => false :: false :: t) ih.2.2⟩

private theorem code_log (r : ℕ) (z : Word Pair) (pos : 0 < z.length) :
    let h := header r (z.map Prod.fst)
    let t := log (h ++ tail r z)
    t.flatMap raw = h ∧ t.flatMap data = z ∧ t.flatMap emit = padded r (z.map Prod.snd) := by
  obtain ⟨a,eq⟩ : ∃ a, (r+1)*z.length = a+1 := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos (Nat.succ_pos r) pos).ne'
  have count : 2*(r+10)*z.length = 2*a+3*(6*z.length)+2 := by
    rw [Nat.succ_mul] at eq
    rw [Nat.mul_assoc,Nat.add_mul]
    omega
  obtain ⟨fst,snd,out⟩ := fill a (6*z.length)
  dsimp only
  rw [scan_header,tail,eq,List.replicate_succ,List.append_assoc,scan_pairs,List.cons_append,scan]
  simp only [List.flatMap_append,List.flatMap_map,List.flatMap_assoc,step,raw,data,emit,
    events,List.flatMap_cons,List.flatMap_nil,fst,snd,out,padded,List.length_map,count]
  have nothing (v : Bits) : v.flatMap (fun _ => ([] : Bits)) = [] := by simp
  simp [← List.map_eq_flatMap,nothing,List.replicate_succ]

/-- Every live input has a checked completion. Only its length
matters, not the particular certificate bits used to achieve it. -/
theorem complete (r : ℕ) (A : Advice Bool Bool) (w : Bits)
    (live : A w ≠ List.replicate w.length false) :
    ∃ t : Bits, t.length = (r+10)*w.length ∧
      advice r A (header r w ++ t) = padded r (A w) := by
  have ne : w ≠ [] := fun e => live (List.length_eq_zero_iff.mp (by simp [e]) |>.trans
    (by simp [e]))
  let z := w ⨂ A w
  have first : z.map Prod.fst = w := List.map_fst_zip (A.len w).ge
  have len : z.length = w.length := by rw [← List.length_map (f := Prod.fst),first]
  have snd : z.map Prod.snd = A w := List.map_snd_zip (A.len w).le
  have n : (tail r z).length = (r+10)*w.length := by
    simp [tail,List.length_flatMap,triple,List.map_const',len]
    ring
  have size_ok : (header r w ++ tail r z).length = size r z.length := by
    rw [List.length_append,header_length,n,size,len]
    ring
  have ⟨head,cert,out⟩ := code_log r z (len ▸ List.length_pos_of_ne_nil ne)
  rw [first] at head cert out
  rw [snd] at out
  have valid : header r w ++ tail r z ∈ guard r A := by
    obtain ⟨T,eq⟩ := trace
    have l : (log (header r w ++ tail r z)).length = size r z.length := by
      rw [← eq,advice_len,size_ok]
    change ok r A _
    simp only [ok,cert,head,first,l,out,true_and]
    refine ⟨⟨(A.zip_mem_graph_language_iff w _ (A.len w)).mpr rfl,
      by rw [snd,len];exact live⟩,?_⟩
    simp only [padded,List.length_append,List.length_cons,List.length_replicate,advice_len,size,len]
    ring
  exact ⟨tail r z,n,by simp only [advice,ite_eq_left valid,out]⟩

end CellularAutomata.Chunks.BinaryGuard
