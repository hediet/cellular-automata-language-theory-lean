import CellularAutomata.proofs.advice_theory.chunks.match_repair

/-!
# From padded trials to every packet of a group

One fork per trial gives a stream of acceptance bits in the original
order. A bit keeps or discards the whole framed trial. Match the kept
words locally, then use a second run with a branch per destination and
the variable number of repair forks inside it.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {X Y β : Type} {J : ℕ → List X} {G L : X → ℕ} {src : X → List (Word Bool × Word β)}
    {want : X → Word Bool → Word β} {test : X → Word (Rectangle.Label β) → Bool} {C D : ℕ}

namespace Trials

open Matching

private abbrev Probes (J : ℕ → List X) (test : X → Word (Rectangle.Label β) → Bool) (n : ℕ) :=
  ∀ f : X → Script (Rectangle.Label β), Printed J f → (∀ x, (f x).depth ≤ n) →
    Printable fun b => (J b).flatMap fun x => ((f x).visit []).2.map (test x)

private def indexed (l : X → List Y) (x : X) := (l x).map (x,·)

private theorem descend [Alphabet β] (probe : Probes J test 2) (l : X → List Y)
    (count : Meter J fun x => (indexed l x).length) :
    Probes (rows J (indexed l)) (fun i => test i.1) 1 := by
  intro f body depth
  refine (probe _ (body.each count) (fun _ => Script.depth_each fun i _ => depth i)).congr ?_
  intro b
  simp only [Script.visit_each,List.map_flatMap,rows,indexed,List.flatMap_assoc,List.flatMap_map]

private def query (e : Entry β) : Word (Rectangle.Label β) :=
  e.1.map Rectangle.digit ++ (e.2.map some).map fun a => Rectangle.key (.check a)

private def accepted (src : X → List (Entry β)) (test : X → Word (Rectangle.Label β) → Bool)
    (x : X) := (src x).filter fun e => test x (query e)

private theorem keep [Alphabet Y] {f : X → Word Y} {ok : X → Bool}
    (input : Frames J f) (results : Items J ok) :
    Frames J fun x => if ok x then enclose (f x) else [] := by
  have framed := input.act enclose (From.input _ _).enclose (by simpa using input.fit)
  have count : Meter J fun x => if ok x then 1 else 0 := by
    refine (results.frame.filterMap fun b => if b then some () else none).congr fun x => ?_
    cases h : ok x <;> simp [h]
  refine (framed.copies count (framed.fits.mono ?_)).congr ?_
  · intro x
    cases ok x <;> simp
  intro x
  cases ok x <;> simp

private theorem checked [Alphabet β]
    (source : Frames J fun x => (src x).flatMap (enclose ∘ payload))
    (probe : Probes J test 2) :
    Frames J fun x => (accepted src test x).flatMap (enclose ∘ payload) := by
  have count : Meter J fun x => (indexed src x).length := by
    refine (source.filterMap fun a => if a.isSome then none else some ()).congr fun x => ?_
    simp [indexed,List.filterMap_flatMap,enclose,List.filterMap_map,Function.comp_def,
      ← List.map_eq_flatMap,List.map_const']
  have records : Frames (rows J (indexed src)) fun i => payload i.2 := by
    refine Frames.split (source.congr fun x => ?_)
    rw [indexed,List.flatMap_map]; rfl
  have labels : Frames (rows J (indexed src)) fun i => query i.2 := by
    refine (records.map (Sum.elim Rectangle.digit (fun v => Rectangle.key (.check (some v))))).congr ?_
    intro i
    simp [payload,query,List.map_map,Function.comp_def]
  have taps := descend probe src count _ ((Printed.write labels).seq (Printed.probe labels))
    (fun _ => Nat.zero_le _)
  have results : Items (rows J (indexed src)) fun i => test i.1 (query i.2) := by
    refine taps.congr fun b => ?_
    simp [Script.visit,← List.map_eq_flatMap]
  refine ((keep records results).join count).congr fun x => ?_
  rw [accepted,indexed,List.flatMap_map]
  induction src x with
  | nil => rfl
  | cons e s ih => cases h : test x (query e) <;> simp [h,ih]

private theorem found [Alphabet β]
    (correct : ∀ x e, e ∈ src x → (test x (query e) = true ↔ e.2 = want x e.1))
    (x : X) (v : Word Bool) :
    find (accepted src test x) v = if (v,want x v) ∈ src x then want x v else [] := by
  have member (p : Word β) :
      (v,p) ∈ accepted src test x ↔ (v,p) ∈ src x ∧ p = want x v := by
    rw [accepted,List.mem_filter]
    exact and_congr_right fun h => correct x _ h
  unfold find
  cases h : (accepted src test x).find? (fun e => e.1 == v) with
  | none =>
    have missing : (v,want x v) ∉ src x := by
      intro mem
      have := List.find?_eq_none.mp h _ ((member _).mpr ⟨mem,rfl⟩)
      simp at this
    simp [missing]
  | some e =>
    obtain ⟨u,p⟩ := e
    have eq : u = v := by simpa using List.find?_some h
    subst u
    obtain ⟨mem,rfl⟩ := (member _).mp (List.mem_of_find?_eq_some h)
    simp [mem]

private theorem valid {b : ℕ} {i : X × Word Bool} (hi : i ∈ rows J (branches G) b) :
    i.2.length = G i.1 := by
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact Fan.mem.mp hv

private theorem onKeys {f g : X × Word Bool → Word Y}
    (h : Frames (rows J (branches G)) f)
    (eq : ∀ i, i.2.length = G i.1 → f i = g i) :
    Frames (rows J (branches G)) g :=
  h.pack.congr fun _ => List.flatMap_congr fun i hi => congrArg enclose (eq i (valid hi))

end Trials

open Trials

theorem Frames.matchTrials [Alphabet β]
    (source : Frames J fun x =>
      (src x).flatMap fun e => enclose (e.1.map Sum.inl ++ e.2.map Sum.inr))
    (bits : Meter J G) (width : Meter J L) (power : Meter J fun x => 2^G x)
    (size : ∀ x e, e ∈ src x → e.1.length = G x ∧ e.2.length = L x)
    (pos : ∀ x, 0 < L x) (le : ∀ x, G x ≤ L x)
    (count : ∀ x, (src x).length ≤ C*2^G x)
    (space : Fits J fun x => 2^G x*L x)
    (time : ∀ b x, x ∈ J b → (2^G x*L x)^2 ≤ D*(b+1))
    (word : ∀ x (v : Word Bool), v.length = G x → (want x v).length = L x)
    (probe : ∀ f : X → Script (Rectangle.Label β), Printed J f → (∀ x, (f x).depth ≤ 2) →
      Printable fun b => (J b).flatMap fun x => ((f x).visit []).2.map (test x))
    (check : ∀ x (v : Word Bool) (p : Word β), v.length = G x → p.length = L x →
      (test x (v.map Rectangle.digit ++
        (p.map some).map (fun a => Rectangle.key (.check a))) = true ↔ p = want x v))
    (letter : ∀ x (v : Word Bool) i a, v.length = G x → i < L x →
      test x (v.map Rectangle.digit ++
        (mask (L x) i a).map (fun u => Rectangle.key (.check u))) =
        decide ((want x v)[i]? = some a))
    (budget : Fits (rows J (branches G)) fun i =>
      if (i.2,want i.1 i.2) ∈ src i.1 then 0 else L i.1*L i.1) :
    Frames (rows J (branches G)) fun i => want i.1 i.2 := by
  have filtered := checked (src := src) source probe
  have matched := filtered.matchKeys bits width power
    (fun x e h => size x e (List.mem_filter.mp h).1) pos le
    (fun x => (List.length_filter_le _ _).trans (count x)) space time
  have correct (x e) (h : e ∈ src x) : test x (query e) = true ↔ e.2 = want x e.1 :=
    check x e.1 e.2 (size x e h).1 (size x e h).2
  -- Off the printed rows only, give the total repair functions a valid key.
  let key (i : X × Word Bool) :=
    if i.2.length = G i.1 then i.2 else List.replicate (G i.1) false
  have validKey (i) : (key i).length = G i.1 := by
    unfold key
    split
    · assumption
    simp
  let answer (i) := want i.1 (key i)
  let stored (i) := if (key i,answer i) ∈ src i.1 then answer i else []
  have keys : Frames (rows J (branches G)) key :=
    onKeys (bits.branch_names power (space.mono fun x => Nat.mul_le_mul_left _ (le x)))
      fun i hi => by simp [key,hi]
  have saved : Frames (rows J (branches G)) stored := by
    refine onKeys matched fun i hi => ?_
    simp [stored,answer,key,hi,found correct]
  have sound (i) : stored i = [] ∨ stored i = answer i := by unfold stored; split <;> simp
  have paid : Fits (rows J (branches G)) fun i => if stored i = [] then L i.1*L i.1 else 0 := by
    obtain ⟨B,bill⟩ := budget
    refine ⟨B,fun b => (List.sum_le_sum ?_).trans (bill b)⟩
    intro i hi
    have hv := valid hi
    have live : want i.1 i.2 ≠ [] :=
      List.ne_nil_of_length_pos (by rw [word i.1 i.2 hv]; exact pos _)
    by_cases h : (i.2,want i.1 i.2) ∈ src i.1 <;> simp [stored,answer,key,hv,h,live]
  have repaired : Frames (rows J (branches G)) answer :=
    keys.repairKeys (test := fun i => test i.1) saved (width.onBranches power space)
      validKey (fun i => le i.1) (fun i => word _ _ (validKey i)) sound paid
      (descend probe (fun x => Fan.names (G x)) power.branchCount)
      (fun i j a hj => letter _ _ j a (validKey i) hj)
  exact onKeys repaired fun i hi => by simp [answer,key,hi]

end CellularAutomata.Advice.Unary
