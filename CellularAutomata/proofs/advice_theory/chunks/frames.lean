import CellularAutomata.proofs.advice_theory.chunks.roll

/-!
# Synchronizing variable-size fields

Use an explicit end even for an empty field. Two printed tapes with
the same field index can then be merged by a controller alternating
between their stacks. The indices are specifications, not inputs.
-/

namespace CellularAutomata.Advice.Unary

variable {A B X : Type}

def enclose (w : Word A) := w.map some ++ [none]

@[simp] theorem enclose_length (w : Word A) : (enclose w).length = w.length+1 := by simp [enclose]

def Frames (J : ℕ → List X) (f : X → Word A) :=
  Printable fun b => (J b).flatMap (enclose ∘ f)

def Meter (J : ℕ → List X) (d : X → ℕ) := Frames J (fun x => List.replicate (d x) ())

namespace Frames

variable {J : ℕ → List X} {f : X → Word A} {g : X → Word B}

theorem congr (h : Frames J f) {v : X → Word A} (eq : ∀ x, f x = v x) : Frames J v :=
  funext eq ▸ h

theorem pack (h : Frames J f) : Printable (fun b => (J b).flatMap (enclose ∘ f)) := h

theorem flat [Alphabet A] (h : Frames J f) : Printable (fun b => (J b).flatMap f) := by
  refine (h.pack.filterMap id).congr fun b => ?_
  simp [List.filterMap_flatMap,enclose,List.filterMap_map,Function.comp_def]

theorem filterMap [Alphabet A] [Alphabet B] (h : Frames J f) (p : A → Option B) :
    Frames J (fun x => (f x).filterMap p) := by
  let m : Option A → Option (Option B) := fun a => a.elim (some none) fun i => (p i).map some
  refine (h.pack.filterMap m).congr fun b => ?_
  simp only [List.filterMap_flatMap,Function.comp_def,enclose,List.filterMap_append,List.filterMap_map,
    List.map_filterMap,List.filterMap_cons,List.filterMap_nil,m,Option.elim_some,Option.elim_none]

theorem map (h : Frames J f) (p : A → B) : Frames J (fun x => (f x).map p) := by
  refine (h.pack.map (Option.map p)).congr fun b => ?_
  simp [List.map_flatMap,Function.comp_def,enclose,List.map_map]

theorem length (h : Frames J f) : Meter J (fun x => (f x).length) :=
  (h.map fun _ => ()).congr fun _ => List.map_const' ..

theorem fill [Alphabet A] [Alphabet B] (h : Frames J f)
    (p : ∀ x, (g x).length = (f x).length) (data : Printable fun b => (J b).flatMap g) :
    Frames J g := by
  refine Printable.restore (fun a : Option B => a.map (fun _ => ())) id (fun u y => u.bind fun _ => y)
    (by rintro (_|_) _ <;> rfl) Option.isSome (by rintro (_|_) <;> rfl) ?_ ?_
  · refine (h.map (fun _ => ())).pack.congr fun b => ?_
    simp [List.map_flatMap,Function.comp_def,List.map_map,enclose,List.map_const',p]
  refine data.congr fun b => ?_
  simp [List.filterMap_flatMap,enclose,List.filterMap_map,Function.comp_def]

theorem zip [Alphabet A] [Alphabet B] (h : Frames J f) (k : Frames J g)
    (len : ∀ x, (f x).length = (g x).length) : Frames J (fun x => (f x).zip (g x)) := by
  have eq (l : List X) :
      (l.flatMap (enclose ∘ f)).zip (l.flatMap (enclose ∘ g)) =
        l.flatMap (fun x => (enclose (f x)).zip (enclose (g x))) := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons,List.flatMap_cons,List.zip_append (by simp [len]),
        ih,List.flatMap_cons]; rfl
  let combine (a : Option A × Option B) := a.1.bind fun i => a.2.map (i,·)
  refine ((h.pack.zip k.pack).map combine).congr fun b => ?_
  rw [eq,List.map_flatMap]
  apply List.flatMap_congr
  intro x _
  simp [enclose,List.zip_append (by simp [len] : ((f x).map some).length = ((g x).map some).length),
    List.zip_map,combine,Function.comp_def,List.map_map]

theorem const [Alphabet A] [Alphabet B] (h : Frames J f) (l : Word B) : Frames J (fun _ => l) := by
  refine (h.pack.flatMap fun a => if a.isSome then [] else enclose l).congr fun b => ?_
  simp [enclose,List.flatMap_assoc,List.flatMap_map,Function.comp_def,
    show ∀ u : Word A, u.flatMap (fun _ => ([] : Word (Option B))) = [] by simp]

private abbrev Merge (A : Type) := Bool × Word (Option A) × Word (Option A) × Word (Option A)

private def merge : Merge A → Merge A
  | (false,some a :: l,r,u) => (false,l,r,some a :: u)
  | (false,none :: l,r,u) => (true,l,r,u)
  | (true,l,a :: r,u) => (a.isSome,l,r,a :: u)
  | x => x

private def row (z : Merge A) (p : ℕ) :=
  (z.1,tape z.2.1 p,tape z.2.2.1 p,tape z.2.2.2 p)

private theorem advance [Alphabet A] :
    Local (row (A := A)) (row ∘ merge) := by
  have input := From.input (fun _ => 0) (row (A := A))
  have l : Local row (fun z : Merge A => tape z.2.1) := input.map fun v => v.2.1
  have r : Local row (fun z : Merge A => tape z.2.2.1) := input.map fun v => v.2.2.1
  have out : Local row (fun z : Merge A => tape z.2.2.2) := input.map fun v => v.2.2.2
  have left := From.branch (l.top.map Option.isSome)
    ((l.top.map (fun x => x = some none |> decide)).pair
      (l.pop.pair (r.pair (From.branch (l.top.map fun x => (x.getD none).isSome)
        (out.push (l.top.map (·.getD none))) out)))) input
  have right := From.branch (r.top.map Option.isSome)
    ((r.top.map (fun x => (x.getD none).isSome)).pair
      (l.pair (r.pop.pair (out.push (r.top.map (·.getD none)))))) input
  refine (From.branch (input.map Prod.fst |>.root) right left).congr ?_
  rintro ⟨p,l,r,u⟩ j
  cases p
  · cases l with
    | nil => rfl
    | cons a _ => cases a <;> rfl
  cases r <;> rfl

private theorem left (a : Word A) (l r u : Word (Option A)) :
    merge^[(enclose a).length] (false,enclose a ++ l,r,u) =
      (true,l,r,(a.map some).reverse ++ u) := by
  induction a generalizing u with
  | nil => rfl
  | cons a w ih =>
    rw [enclose_length,List.length_cons,← enclose_length,Function.iterate_succ_apply]
    simpa [enclose,merge] using ih (some a :: u)

private theorem right (a : Word A) (l r u : Word (Option A)) :
    merge^[(enclose a).length] (true,l,enclose a ++ r,u) =
      (false,l,r,(enclose a).reverse ++ u) := by
  induction a generalizing u with
  | nil => rfl
  | cons a w ih =>
    rw [enclose_length,List.length_cons,← enclose_length,Function.iterate_succ_apply]
    simpa [enclose,merge] using ih (some a :: u)

private theorem done (f g : X → Word A) (s : List X) (u : Word (Option A)) (t : ℕ)
    (enough : (s.flatMap (enclose ∘ f)).length + (s.flatMap (enclose ∘ g)).length ≤ t) :
    merge^[t] (false,s.flatMap (enclose ∘ f),s.flatMap (enclose ∘ g),u) =
      (false,[],[],(s.flatMap fun x => enclose (f x ++ g x)).reverse ++ u) := by
  induction s generalizing u t with
  | nil => exact Function.iterate_fixed (by rfl) t
  | cons x s ih =>
    simp only [List.flatMap_cons,Function.comp_apply,List.length_append] at enough ⊢
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
      (show (enclose (g x)).length+(enclose (f x)).length ≤ t by omega)
    rw [hk,Nat.add_comm _ k,Function.iterate_add_apply,Function.iterate_add_apply,left,right,
      ih _ k (by omega)]
    simp [enclose]

theorem append [Alphabet A] {g : X → Word A} (h : Frames J f) (k : Frames J g) :
    Frames J fun x => f x ++ g x := by
  obtain ⟨l,hl⟩ := h.pack.short
  obtain ⟨r,hr⟩ := k.pack.short
  let first (b) : Merge A := (false,(J b).flatMap (enclose ∘ f),(J b).flatMap (enclose ∘ g),[])
  let last (b) : Merge A := (false,[],[],((J b).flatMap fun x => enclose (f x ++ g x)).reverse)
  have init : Built (row ∘ first) :=
    (From.const false).pair (From.pair h (From.pair k From.empty))
  have run (b t) (time : (l+r)*(b+1) ≤ t) : merge^[t] (first b) = last b := by
    rw [Nat.add_mul] at time
    simpa using done f g (J b) [] t ((Nat.add_le_add (hl b) (hr b)).trans time)
  have back : Printable fun b => ((J b).flatMap fun x => enclose (f x ++ g x)).reverse :=
    (Built.loop init advance _ run).map fun z => z.2.2.2
  exact back.rev.congr fun _ => List.reverse_reverse _

end Frames
end CellularAutomata.Advice.Unary
