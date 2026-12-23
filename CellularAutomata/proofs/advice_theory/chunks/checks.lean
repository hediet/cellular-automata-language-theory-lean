import CellularAutomata.proofs.advice_theory.chunks.offers

/-!
# Ordinary checks under the low-address fan

Verification and variable-length repair use the same interface:
print any depth-two script per group and read the checks in its
visit order. The long common header and low digits are not charged
again inside a group.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Rectangle Script

variable {β I X : Type} [Alphabet β] {T : Reader (Label β) β} {D a : ℕ}

abbrev places (J : ℕ → List X) (r : X → Rectangle) :=
  rows (groups J r) (branches fun i => (r i.1).G)

namespace Checks

-- Complete the specification on malformed names, which never occur in the fan.
def low (r : Rectangle) (u : Word Bool) :=
  if u.length = r.k-r.G then u else List.replicate (r.k-r.G) false

theorem length (r : Rectangle) (u : Word Bool) : (low r u).length = r.k-r.G := by
  unfold low
  split <;> simp_all

def test (C : CA_rt (Label β)) (r : Rectangle) (u : Word Bool) (x : Word (Label β)) :=
  C.accepts (r.header ++ (low r u).map digit ++ x)

def want (A : Advice Unit β) (z : Fin 12) (r : Rectangle) (u v : Word Bool) :=
  expected A r z (low r u ++ v)

private theorem prepend {α : Type} (p : Script α) (w x : Word α) :
    p.visit (w ++ x) = (w ++ (p.visit x).1,(p.visit x).2.map (w ++ ·)) := by
  induction p generalizing x with
  | write => simp [visit]
  | probe => rfl
  | branch _ ih => simp [visit,ih]
  | seq _ _ left right => simp [visit,left,right]

variable {P : ℕ → Prop} [DecidablePred P] [Alphabet I] {e : Edges I β}
    {r : Subtype P → Rectangle}

theorem probes (assign : Assigned e r) (h : Sheet (jobs P) r T D a) (C : CA_rt (Label β))
    (f : Subtype P × Word Bool → Script (Label β)) (pr : Printed (groups (jobs P) r) f)
    (depth : ∀ i, (f i).depth ≤ 2) :
    Printable fun b => (groups (jobs P) r b).flatMap fun i =>
      ((f i).visit []).2.map (test C (r i.1) i.2) := by
  let tree (t : Subtype P) := Fan.tree digit a (lowBits r t) fun u => f (t,u)
  let p (t) := seq (write ((r t).header.drop ((r t).n-(r t).d))) (tree t)
  have plan : Printed (jobs P) p :=
    (Printed.write h.header).seq (Printed.tree (g := fun t u => f (t,u)) digit a
      h.bits h.count h.fan pr)
  have fit (t) : (p t).depth ≤ 2+a+1 :=
    max_le (Nat.zero_le _) (Fan.tree_depth _ _ _ _ (fun _ _ => depth _))
  have run := assign.selected.probe assign.ledger (blank β) _ plan fit C.toCellAutomaton
  refine run.congr fun b => ?_
  rw [groups,rows,List.flatMap_assoc]
  apply List.flatMap_congr
  intro t _
  rw [assign.origin,← plain_header (h.valid t),branches,List.flatMap_map]
  simp only [p,tree,visit,List.take_append_drop,Fan.tree_visit,List.nil_append,List.map_flatMap]
  apply List.flatMap_congr
  intro u hu
  let x := (r t).header ++ u.map (digit (β := β))
  have eq := prepend (f (t,u)) x []
  rw [List.append_nil] at eq
  rw [eq,List.map_map]
  apply List.map_congr_left
  intro y _
  have pos := (dimensions (h.valid t)).2.1
  have nz : x ++ y ≠ [] := List.ne_nil_of_length_pos (by simp [x];omega)
  change Endpoints.answer C.toCellAutomaton (x ++ y) = test C (r t) u y
  unfold lowBits at hu
  rw [Endpoints.answer,ite_eq_right nz,test,low,ite_eq_left (Fan.mem.mp hu)]
  rfl

variable (A : Advice Unit β) (cl : A.rt_closed) (z : Fin 12)
    {s : Rectangle} {u v : Word Bool}

omit [Alphabet β] in
private theorem query_eq (s : Rectangle) (u v : Word Bool) (w : Word (Option β)) :
    s.header ++ (low s u).map digit ++
      (v.map digit ++ w.map fun l => key (.check l)) = s.query (low s u ++ v) w := by
  simp only [query,Rectangle.input,List.map_append,List.map_map,List.append_assoc]; rfl

theorem word (ok : s.Valid) (bits : v.length = s.G) {p : Word β} (size : p.length = s.L) :
    test (tests A cl (s.lane z)) s u
      (v.map digit ++ (p.map some).map (fun l => key (.check l))) = true ↔
        p = want A z s u v := by
  rw [test,query_eq]
  exact check A z cl ok (by rw [List.length_append,length,bits,Nat.sub_add_cancel ok.group.1]) size

theorem single (ok : s.Valid) (bits : v.length = s.G) {i : ℕ} (lt : i < s.L) (b : β) :
    test (tests A cl (s.lane z)) s u
      (v.map digit ++ (Unary.mask s.L i b).map (fun l => key (.check l))) =
        decide ((want A z s u v)[i]? = some b) := by
  rw [test,query_eq,want,List.getElem?_eq_getElem (by rwa [expected_length])]
  simpa only [Option.some.injEq,Unary.mask,Rectangle.mask] using Rectangle.get A z cl ok
    (ds := low s u ++ v) (by rw [List.length_append,length,bits,Nat.sub_add_cancel ok.group.1]) lt b

end Checks
end CellularAutomata.Advice.Unary
