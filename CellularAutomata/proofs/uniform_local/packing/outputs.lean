import CellularAutomata.proofs.uniform_local.packing.script
import CellularAutomata.proofs.uniform_local.packing.columns
import Mathlib.Data.List.Forall2

/-!
# Reading a loaded script in order

Self-copies are recognizable locally, including at site zero. At one
common stopping time their latched values, read from left to right,
give all the requested endpoint tests with repetitions intact.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

namespace Script

variable {α β I : Type} [DecidableEq I]

private def tap : Pipe.Op α I → Option I
  | .copy i j => if i = j then some i else none
  | .add _ _ => none

def sites (tape : ℕ → Pipe.Op α I) (start n : ℕ) :=
  (List.range' start n).filterMap fun j => (tap (tape j)).map (j,·)

def Connected (tape : ℕ → Pipe.Op α I) (n : ℕ) (q : ℕ × I) (w : Word α) :=
  ∃ (a : Word (Pipe.Op α I)) (i : I), q = (a.length,i) ∧ a.length < n ∧
    Pipe.Loaded tape a ∧ tape a.length = .copy i i ∧ Pipe.tapes (a ++ [.copy i i]) i = w

private theorem links (tape : ℕ → Pipe.Op α I) (l : Word (Pipe.Op α I)) (load : Pipe.Loaded tape l)
    (a b : Word (Pipe.Op α I)) (eq : l = a ++ b) :
    List.Forall₂ (Connected tape l.length) (sites tape a.length b.length) (log b (Pipe.tapes a)) := by
  induction b generalizing a with
  | nil => simp [sites,log]
  | cons op b ih =>
    have atA : tape a.length = op := by
      subst l
      rw [load _ (by simp),List.getElem_append_right le_rfl]; simp
    have tail := ih (a ++ [op]) (by simpa)
    rw [List.length_append,List.length_singleton,Pipe.tapes_snoc] at tail
    unfold sites at *
    rw [List.length_cons,List.range'_succ,List.filterMap_cons,atA]
    cases op with
    | add => exact tail
    | copy i j =>
      by_cases e : i = j
      · subst j
        rw [show tap (.copy i i : Pipe.Op α I) = some i by simp [tap],Option.map_some,
          log,ite_eq_left (rfl : i = i)]
        refine .cons ⟨a,i,rfl,by rw [eq]; simp,?_,atA,?_⟩ tail
        · intro j lt
          subst l
          rw [load j (by simp;omega),List.getElem_append_left lt]
        simp [Pipe.tapes_snoc,Pipe.Op.act]
      rw [show tap (.copy i j : Pipe.Op α I) = none by simp [tap,e],Option.map_none,
        log,ite_eq_right e]
      exact tail

variable (C : CArtTransducer α β) (tape : ℕ → Pipe.Op α I)

def latched (t : ℕ) (q : ℕ × I) :=
  let s := (Column.ordinary C).pipe.line (Column.empty (fun _ => ())) tape t q.1
  (s.2.bind fun x => (x q.2).2.2.2).map C.project

theorem Connected.result {q : ℕ × I} {n t : ℕ} {w : Word α}
    (conn : Connected tape n q w) (pos : 0 < w.length) (time : n+w.length ≤ t) :
    latched C tape t q = some (C.trace w (w.length-1)) := by
  obtain ⟨a,i,rfl,lt,pre,here,atSite⟩ := conn
  have hit := Column.endpoint C tape pre _ here i atSite pos
    (t := t-(a.length+1)) (by omega)
  rwa [show a.length+(t-(a.length+1))+1 = t by omega] at hit

variable (p : Script α) (m : ℕ)

def install (i : ℕ) := (code m p 0)[i]?.getD (.copy 0 0)

def ports := sites (p.install m) 0 p.size

variable {m}

theorem wired (depth : p.depth ≤ m) :
    List.Forall₂ (Connected (p.install m) p.size) (p.ports m) (p.visit []).2 := by
  have load : Pipe.Loaded (p.install m) (code m p 0) := by
    intro i hi
    rw [install,List.getElem?_eq_getElem hi]; rfl
  simpa only [ports,List.length_nil,code_size,Pipe.tapes,List.foldl_nil,deploy p depth] using
    links _ _ load [] _ rfl

theorem execute {n t : ℕ} (depth : p.depth ≤ m)
    (lengths : ∀ w ∈ (p.visit []).2, 0 < w.length ∧ w.length ≤ n)
    (time : p.size+n ≤ t) :
    (p.ports m).map (latched C (p.install m) t) =
      (p.visit []).2.map fun w : Word α => some (C.trace w (w.length-1)) := by
  obtain ⟨len,h⟩ := List.forall₂_iff_get.mp (p.wired depth)
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  rw [List.length_map] at hi hj
  obtain ⟨pos,le⟩ := lengths _ (List.getElem_mem hj)
  rw [List.getElem_map,List.getElem_map]
  exact (h i hi hj).result C _ pos (by simp only [List.get_eq_getElem]; omega)

variable [DecidableEq α]

/-- Name a tap by its logical input. `wired` allows any occurrence
in the script order; duplicates give the same answer. -/
def pin (m : ℕ) (w : Word α) :=
  ((p.ports m)[(p.visit []).2.idxOf w]?).getD (0,0)

theorem pinned (depth : p.depth ≤ m) {w : Word α} (mem : w ∈ (p.visit []).2) :
    Connected (p.install m) p.size (p.pin m w) w := by
  obtain ⟨len,h⟩ := List.forall₂_iff_get.mp (p.wired depth)
  have lt := List.idxOf_lt_length_of_mem mem
  have ht := lt.trans_eq len.symm
  simpa only [pin,List.getElem?_eq_getElem ht,Option.getD_some,List.get_eq_getElem,
    List.getElem_idxOf lt] using h _ ht lt

def reply (m t : ℕ) (w : Word α) := latched C (p.install m) t (p.pin m w)

theorem reply_eq (depth : p.depth ≤ m) {w : Word α} (mem : w ∈ (p.visit []).2)
    (pos : 0 < w.length) {t : ℕ} (time : p.size+w.length ≤ t) :
    reply C p m t w = some (C.trace w (w.length-1)) :=
  (p.pinned depth mem).result C _ pos time

end Script
end CellularAutomata.UniformLocal.Pace.Packing
