import CellularAutomata.proofs.advice_theory.chunks.header_bits
import CellularAutomata.proofs.uniform_local.packing.payload

/-!
# A physical header after the shared blank prefix

Print the start and quarter independently of the reversed mark tape,
so they can coincide with data. The alignment uses only the deadline
modulo twelve and the short lengths, never a copy of the entire prefix.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing

variable {A B X : Type} {J : ℕ → List X} {r : X → Rectangle}

namespace Header

private def residue (m : ℕ) [NeZero m] (n : ℕ) : Fin m :=
  ⟨n%m,Nat.mod_lt _ (NeZero.pos _)⟩

private theorem tick (m : ℕ) [NeZero m] (n : ℕ) :
    residue m ((residue m n).val+1) = residue m (n+1) :=
  Fin.ext (Nat.mod_add_mod ..)

private theorem remainders {d : X → ℕ} (h : Meter J d) (m : ℕ) [NeZero m] :
    Items J fun x => residue m (d x) := by
  let row (n _ : ℕ) := residue m n
  refine Frames.single (h.units.scan (v := row) 0 (fun n _ => n+1)
    (fun n => [residue m n]) (.const _) (fun _ => ?_) (From.empty.push (From.input _ row))
    (by simpa using h.units.count) ?_)
  · exact ((From.input _ row).map fun i => residue m (i.val+1)).congr fun n _ => tick m n
  intro x
  suffices (List.replicate (d x) ()).foldl (fun n _ => n+1) 0 = d x by rw [this]
  induction d x with
  | zero => rfl
  | succ n ih => rw [List.replicate_add,List.foldl_append,ih]; rfl

private theorem quarter {d : X → ℕ} (h : Meter J d) : Meter J fun x => d x/4 := by
  let row (n p : ℕ) := (residue 4 n,segment (n/4) p)
  have a : Local row (fun n _ => residue 4 n) := (From.input _ row).map Prod.fst
  have b : Local row (fun n => segment (n/4)) := (From.input _ row).map Prod.snd
  refine h.tally (u := row) ((From.const _).pair (From.fixed _ _ _)) ?_ b
    (h.fits.mono fun _ => Nat.div_le_self ..)
  refine ((a.map fun i => residue 4 (i.val+1)).pair
    (From.branch (a.map fun i => decide (i.val = 3)) (b.increase 1) b)).congr ?_
  intro n p
  refine Prod.ext (tick 4 n) ?_
  by_cases eq : n%4 = 3
  · simp [row,residue,eq,show (n+1)/4 = n/4+1 by omega]
  simp [row,residue,eq,show (n+1)/4 = n/4 by omega]

private theorem pair {f : X → A} {g : X → B} (a : Items J f) (b : Items J g) :
    Items J fun x => (f x,g x) :=
  (Printable.zip a b).congr fun _ => List.zip_map'

private theorem pulse [Alphabet A] {n p : X → ℕ} {f : X → A}
    (len : Meter J n) (pos : Meter J p) (letter : Frames J fun x => [f x])
    (off : A) (fit : ∀ x, p x < n x) :
    Frames J fun x => (List.range (n x)).map fun i => if i = p x then f x else off := by
  refine ((pos.fill off).append (letter.append (((len.sub pos).sub (len.const 1)).fill off))).congr
    fun x => ?_
  have := fit x
  apply List.ext_getElem (by simp;omega)
  intro i _ _
  rw [List.getElem_map,List.getElem_range]
  rcases lt_trichotomy i (p x) with before|rfl|after
  · rw [List.getElem_append_left (by simpa using before),List.getElem_replicate,
      ite_eq_right before.ne]
  · rw [List.getElem_append_right (by simp)]
    simp
  rw [List.getElem_append_right (by simpa using after.le),
    List.getElem_append_right (by simp;omega),List.getElem_replicate,ite_eq_right after.ne']

private theorem place [Alphabet A] {n w s : X → ℕ} {f : X → ℕ → A}
    (data : Frames J fun x => (List.range (w x)).map fun i => some (f x i))
    (stop : Meter J s) (len : Meter J n) (fit : ∀ x, w x ≤ s x ∧ s x ≤ n x) :
    Frames J fun x => (List.range (n x)).map fun i =>
      if i < s x ∧ s x ≤ i+w x then some (f x (s x-1-i)) else none := by
  have size : Meter J w := by simpa using data.length
  refine (((stop.sub size).fill none).append (data.rev.append ((len.sub stop).fill none))).congr
    fun x => ?_
  have := fit x
  apply List.ext_getElem (by simp;omega)
  intro i _ _
  rw [List.getElem_map,List.getElem_range]
  by_cases left : i < s x - w x
  · rw [List.getElem_append_left (by simpa using left),List.getElem_replicate,
      ite_eq_right (by omega)]
  rw [List.getElem_append_right (by simp;omega)]
  by_cases live : i < s x
  · rw [List.getElem_append_left (by simp;omega),List.getElem_reverse,List.getElem_map,
      List.getElem_range,ite_eq_left (by omega)]
    simp only [List.length_map,List.length_range,List.length_replicate]
    congr 2
    omega
  rw [List.getElem_append_right (by simp;omega),List.getElem_replicate,ite_eq_right (by omega)]

end Header

open Header

theorem Frames.header {β : Type} [Alphabet β] (ok : ∀ x, (r x).Valid)
    (d : Meter J fun x => (r x).d) (k : Meter J fun x => (r x).k)
    (L : Meter J fun x => (r x).L) (G : Meter J fun x => (r x).G)
    (span : Meter J fun x => (r x).stop-((r x).n-(r x).d)) :
    Frames J fun x => ((r x).header (β := β)).drop ((r x).n-(r x).d) := by
  let len (x : X) := (r x).d-((r x).L+(r x).k)
  have size : Meter J len := d.sub (L.add k)
  have early (x) : (r x).d/4 < len x := by
    have := (ok x).tail
    unfold len; omega
  have first := pulse size (d.const 0) (d.units.const [true]) false
    (fun x => (Nat.zero_le _).trans_lt (early x))
  have q := pulse size (quarter d) ((remainders d 4).map some).frame none early
  have data := place (marks ok d k L G) span size fun x => by
    have := (ok x).left
    have := (ok x).right
    have := (ok x).suffix
    have := (Rectangle.dimensions (ok x)).1
    unfold len; omega
  let emit (z : Bool × Option (Fin 4) × Option Bool) : Rectangle.Label β :=
    ⟨z.1,z.2.1,z.2.2,none⟩
  refine ((first.zip (q.zip data (by simp)) (by simp)).map emit).congr fun x => ?_
  rw [List.zip_map',List.zip_map',List.map_map]
  have := (ok x).left
  have := (ok x).suffix
  have := (Rectangle.dimensions (ok x)).1
  apply List.ext_getElem (by simp [len];omega)
  intro i _ _
  simp only [List.getElem_map,List.getElem_range,List.getElem_drop,Rectangle.header]
  let p := (r x).n-(r x).d
  have inside : (i < (r x).stop-p ∧ (r x).stop-p ≤ i+12*(r x).width) ↔
      p+i < (r x).stop ∧ (r x).stop ≤ p+i+12*(r x).width := by unfold p; omega
  have index : (r x).stop-p-1-i = (r x).stop-1-(p+i) := by unfold p; omega
  dsimp only [p] at inside index
  simp only [Function.comp_apply,inside,index]
  simp [emit,Rectangle.label,residue]

theorem Items.lane (ok : ∀ x, (r x).Valid)
    (d : Meter J fun x => (r x).d) (k : Meter J fun x => (r x).k)
    (L : Meter J fun x => (r x).L)
    (span : Meter J fun x => (r x).stop-((r x).n-(r x).d))
    (n : Items J fun x => (⟨(r x).n%12,by omega⟩ : Fin 12)) (z : Fin 12) :
    Items J fun x => (r x).lane z := by
  let align (a : Fin 12 × Fin 12 × Fin 12 × Fin 12) : Fin 12 :=
    ⟨(((a.2.2.2.val : ℤ)+9*a.2.2.1.val-8*a.1.val-a.2.1.val-z.val)%12).toNat,by omega⟩
  have fields := Header.pair n (Header.pair (remainders d 12)
    (Header.pair (remainders (L.add k) 12) (remainders span 12)))
  refine Printable.congr (fields.map align) fun b => List.map_congr_left fun x _ => ?_
  have := Rectangle.clock z (ok x)
  have := (Rectangle.dimensions (ok x)).1
  have := (ok x).suffix
  have := (ok x).left
  apply Fin.ext
  dsimp only [align,residue]
  omega

end CellularAutomata.Advice.Unary
