import CellularAutomata.proofs.advice_theory.chunks.reader

/-!
# Operations charged to their actual field lengths

The multiplicity of a template can vary across a tape. Charge the
copies to the length of the resulting tape, not to the maximum
multiplicity times the total length of the templates.
-/

namespace CellularAutomata.Advice.Unary

variable {X A B : Type} {J : ℕ → List X} {f : X → Word A} {d e : X → ℕ}

def Items (J : ℕ → List X) (f : X → A) := Printable fun b => (J b).map f

theorem Items.map {u : X → A} (h : Items J u) (p : A → B) : Items J (fun x => p (u x)) :=
  (Printable.map h p).congr fun _ => List.map_map ..

theorem Items.frame [Alphabet A] {u : X → A} (h : Items J u) : Frames J fun x => [u x] := by
  refine (Printable.flatMap h (fun a => enclose [a])).congr fun b => ?_
  rw [List.flatMap_map]; rfl

theorem Frames.single [Alphabet A] {u : X → A} (h : Frames J fun x => [u x]) : Items J u :=
  h.flat.congr fun _ => List.map_eq_flatMap.symm

theorem Frames.replicate (h : Frames J f) (a : B) :
    Frames J (fun x => List.replicate (f x).length a) :=
  (h.map fun _ => a).congr fun _ => List.map_const' ..

namespace Meter

theorem units (h : Meter J d) : Frames J (fun x => List.replicate (d x) ()) := h

theorem fill (h : Meter J d) (a : A) : Frames J (fun x => List.replicate (d x) a) :=
  (h.units.map (fun _ => a)).congr fun _ => by simp

theorem fits (h : Meter J d) : Fits J d := by simpa using h.units.fits

theorem const (h : Meter J d) (n : ℕ) : Meter J (fun _ => n) :=
  h.units.const (List.replicate n ())

theorem add (h : Meter J d) (k : Meter J e) : Meter J fun x => d x + e x :=
  (h.units.append k.units).congr fun _ => (List.replicate_add ..).symm

end Meter

namespace Frames

variable [Alphabet A]

theorem drop (h : Frames J f) (n : Meter J d) : Frames J (fun x => (f x).drop (d x)) := by
  let step (l : Word A) (a : Option A) := a.elim l.tail (· :: l)
  have next (a : Option A) : Local tape (fun l => tape (step l a)) := by
    cases a
    exact (From.input _ tape).pop
    exact (From.input _ tape).push (.const _)
  refine ((h.rev.map some).append (n.fill none)).scan (v := tape) [] step id .empty next
    (From.input _ _) (h.fits.mono (fun _ => by simp)) ?_
  intro x
  rw [List.foldl_append,List.foldl_map]
  have init : (f x).reverse.foldl (fun l a => step l (some a)) [] = f x := by
    simp [step,List.foldl_eq_foldr_reverse]
  rw [init]
  simp only [id_eq]
  induction d x with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_add,List.foldl_append,ih]
    simp [step,← List.drop_one,List.drop_drop]

theorem copies (h : Frames J f) (n : Meter J d)
    (cost : Fits J fun x => d x * (f x).length) :
    Frames J fun x => (List.replicate (d x) (f x)).flatten := by
  let step (l : Word A) (a : Option A) := a.elim l (· :: l)
  let out (l : Word A) (a : Option A) := if a.isSome then [] else l
  have next (a : Option A) : Local tape (fun l => tape (step l a)) := by
    cases a
    exact From.input _ _
    exact (From.input _ tape).push (.const _)
  have read (a : Option A) : Local tape (fun l => tape (out l a)) := by
    cases a
    exact From.input _ _
    exact .empty
  have load (w l : Word A) : Press.run step out l (w.map some) = (w.reverse ++ l,[]) := by
    induction w generalizing l <;> simp_all [Press.run,step,out]
  have copies (m : ℕ) (w : Word A) :
      (Press.run step out w (List.replicate m none)).2 = (List.replicate m w).flatten := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,Press.run,step,out,ih]
  refine ((h.rev.map some).append (n.fill none)).expand (v := tape) [] step out .empty next read
    (by simpa [List.length_flatten] using cost) ?_
  intro x
  rw [Press.append,load]
  simp [copies]

end Frames

namespace Meter

theorem sub (h : Meter J d) (k : Meter J e) : Meter J fun x => d x - e x :=
  (h.units.drop k).congr fun _ => List.drop_replicate ..

theorem mul (h : Meter J d) (k : Meter J e) (le : Fits J fun x => d x * e x) :
    Meter J fun x => d x * e x := by
  refine (k.units.copies h (by simpa using le)).congr fun x => ?_
  dsimp only
  induction d x with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm,
      List.replicate_add]

theorem scale (h : Meter J d) (k : ℕ) : Meter J (fun x => k*d x) :=
  (h.const k).mul h (h.fits.mul k)

theorem min (h : Meter J d) (k : Meter J e) : Meter J fun x => Min.min (d x) (e x) := by
  have eq : (fun x => d x - (d x - e x)) = (fun x => Min.min (d x) (e x)) := by
    funext x; omega
  exact eq ▸ h.sub (h.sub k)

end Meter

theorem Frames.take [Alphabet A] (h : Frames J f) (n : Meter J d) :
    Frames J (fun x => (f x).take (d x)) := by
  refine (h.rev.drop (h.length.sub n)).rev.congr fun x => ?_
  rw [← List.reverse_take,List.reverse_reverse]

end CellularAutomata.Advice.Unary
