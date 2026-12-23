import CellularAutomata.proofs.advice_theory.chunks.footprints

/-!
# Running every leaf panel of a printed fan

Generate the initial states using the same fan printer, with the
leaf states as its letters and padding on all forks and address bits.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Script

variable {A S X Y Q O W : Type}

namespace Mount

def labels (pad : Q) : Script Q → Word Q
  | .write x => x
  | .probe => [pad]
  | .branch s => pad :: labels pad s
  | .seq s t => labels pad s ++ labels pad t

private def read (pad : Q) : Pipe.Op Q (Fin 1) → Q
  | .add _ a => a
  | .copy .. => pad

private theorem placed (pad : Q) (p : Script Q) (i : ℕ) :
    (Script.code 0 p i).map (read pad) = labels pad p := by
  induction p generalizing i with
  | write x => rw [Script.code,List.map_map]; exact List.map_id _
  | probe => rfl
  | branch p ih => rw [Script.code,List.map_cons,ih]; rfl
  | seq s t l r => rw [Script.code,List.map_append,l,r]; rfl

private theorem each_eq (pad : Q) (l : List W) (f : W → Script Q) :
    labels pad (each l f) = l.flatMap fun i => pad :: labels pad (f i) := by
  induction l <;> simp_all [each,labels]

def layout (pad : Q) (a k : ℕ) (q : Word Q) :=
  labels pad (Fan.tree (fun _ => pad) a k (fun _ => write q))

theorem printed [Alphabet Q] {J : ℕ → List W} {k : W → ℕ} {q : W → Word Q}
    (pad : Q) (a : ℕ) (bits : Meter J k) (power : Meter J fun x => 2^k x)
    (cost : Fits J fun x => Fan.sites a (k x))
    (leaf : Frames (rows J (branches k)) fun i => q i.1) :
    Frames J fun x => layout pad a (k x) (q x) := by
  have tree := Printed.tree (g := fun x _ => write (q x)) (fun _ => pad) a bits power cost
    (Printed.write leaf)
  exact ((tree 0 0).map (read pad)).congr fun _ => placed ..

variable (P : Pipe A S X) (d : Trace X) (M : Panel (Option X) Y Q O)
    (pad : Q) (N : ℕ)

def Runs (p : Script A) (x : Word A) (q : Word Q) (out : Word O) :=
  M.Runs (Taps.showRow P d (footprint p x)) q N out

variable (idle : ∀ n, M.Runs (fun _ => List.replicate n none) (List.replicate n pad) N [])
    {p : Script A} {x : Word A} {q : Word Q} {out : Word O}

include idle

theorem write_first (h : Word A) (body : Runs P d M N p (x ++ h) q out) :
    Runs P d M N (seq (write h) p) x (List.replicate h.length pad ++ q) out := by
  unfold Runs Taps.showRow at *
  simpa only [footprint,visit,List.map_append,List.map_replicate,Option.map_none,
    List.nil_append] using (idle h.length).append body

theorem each_run (l : List W) (s : W → Script A) (init : W → Word Q) (data : W → Word O)
    (h : ∀ w ∈ l, Runs P d M N (s w) x (init w) (data w)) :
    Runs P d M N (each l s) x (l.flatMap fun w => pad :: init w) (l.flatMap data) := by
  have one (w) (hw : w ∈ l) :
      M.Runs (Taps.showRow P d (none :: footprint (s w) x)) (pad :: init w) N (data w) := by
    exact (idle 1).append (h w hw)
  rw [Runs,footprint_each]
  unfold Taps.showRow
  simpa only [Taps.showRow,List.map_flatMap] using Panel.Runs.many l one

theorem run (f : Bool → A) (a k : ℕ) (body : Script A) (data : Word Bool → Word O)
    (leaf : ∀ u, u.length = k → Runs P d M N body (x ++ u.map f) q (data u)) :
    Runs P d M N (Fan.tree f a k (fun _ => body)) x (layout pad a k q)
      ((Fan.names k).flatMap data) := by
  induction a generalizing k x data with
  | zero =>
    simp only [layout,Fan.tree,each_eq,labels,List.map_const']
    apply each_run _ _ _ _ _ idle
    intro u hu
    simpa only [List.length_map] using write_first P d M pad N idle (x := x) (u.map f)
      (leaf u (Fan.mem.mp hu))
  | succ a ih =>
    let j := Nat.log 2 k
    have split := Fan.parts (k-j) j
    rw [Nat.sub_add_cancel (Nat.log_le_self ..)] at split
    conv => arg 8; rw [← split,List.flatMap_assoc]
    simp only [layout,Fan.tree,each_eq,labels,List.map_const']
    apply each_run _ _ _ _ _ idle
    intro u hu
    have go := ih (x := x ++ u.map f) j (fun v => data (u ++ v)) (by
      intro v hv
      have len : (u ++ v).length = k := by
        rw [List.length_append,Fan.mem.mp hu,hv,Nat.sub_add_cancel (Nat.log_le_self ..)]
      simpa only [List.map_append,List.append_assoc] using leaf (u ++ v) len)
    simpa only [layout,List.length_map,List.flatMap_map,j] using
      write_first P d M pad N idle (x := x) (u.map f) go

end Mount
end CellularAutomata.Advice.Unary
