import CellularAutomata.proofs.uniform_local.pace.arrival

/-!
# Intact register histories

Give each departing reference its entire earlier history as a label.
The selected predecessor supplies **all** old blocks, including the
empty block in a skipped frame. No two branches of a search are mixed.
The labels here are mathematical; a machine will carry only a projection.
-/

namespace CellularAutomata.UniformLocal.Diagonal.History

open Motion (arrival move)

variable {α β X Y : Type} [Alphabet α] [Alphabet β]
    (T : Table (Option α) (Option β))

abbrev Chunk := Block (2*budget T+1) β
abbrev Line := ℕ → Chunk T
abbrev Step (X : Type) := Answer (budget T) β (Fin 2 × X)

def blank : Chunk T := pack _ []

/-- One-based indices, with zero denoting an absent mark. -/
def write (r : ℕ) (a : Step T (Line T)) : Line T :=
  fun j => if r+1 == j then a.2 else a.1.elim (blank T) fun h => h.2 j

def data (w : Word α) : ℕ → ℤ → memory T (budget T) (Line T)
  | 0,p => init T _ (word_to_config w p)
  | t+1,p =>
    let bank := fun d => data w t (p+move d)
    update T bank fun d i =>
      write T (frame t (p+move d)) (finish ((bank d).2.2 i))

def command (w : Word α) (t : ℕ) (p : ℤ) (i : T.Slot) :=
  finish ((data T w t p).2.2 i)

def line (w : Word α) (t : ℕ) (p : ℤ) (i : T.Slot) : Line T :=
  write T (frame t p) (command T w t p i)

theorem progress {w : Word α} {t : ℕ} {p : ℤ} {i : T.Slot} {v : Word β}
    (inside : arrival t p < w.length) (hit : Stored T w t p i v) :
    Solves (Predecessor T w (line T w) t p) v (command T w t p i) :=
  labelled_search T w (line T w) (data T w) (fun _ => rfl) (fun _ _ => rfl) inside hit

def blocks (n : ℕ) (h : Line T) : Word (Chunk T) := (List.range n).map fun r => h (r+1)

def output (n : ℕ) (h : Line T) := (blocks T n h).flatMap unpack

@[simp] theorem blocks_length (n : ℕ) (h : Line T) : (blocks T n h).length = n := by
  simp [blocks]

@[simp] theorem output_blank (n : ℕ) : output T n (fun _ => blank T) = [] := by
  simp [output,blocks,List.flatMap_eq_nil_iff,blank]

theorem output_write (r n : ℕ) (a : Step T (Line T)) (lt : r < n)
    (past : Line T) (eq : a.1.elim (fun _ => blank T) Prod.snd = past)
    (silent : ∀ j, r < j → past j = blank T) :
    output T n (write T r a) = output T r past ++ unpack a.2 := by
  have read (j : ℕ) (off : r+1 ≠ j) : write T r a j = past j := by
    rw [← eq,write,ite_eq_right (by simpa using off)]
    cases a.1 <;> rfl
  have snoc (m : ℕ) (v : Line T) :
      output T (m+1) v = output T m v ++ unpack (v (m+1)) := by
    simp [output,blocks,List.range_succ]
  induction n,lt using Nat.le_induction with
  | base =>
    have same : blocks T r (write T r a) = blocks T r past :=
      List.map_congr_left fun j hj => read _ (by have := List.mem_range.mp hj;omega)
    rw [snoc,output,same]
    simp [write,output]
  | succ m le ih =>
    rw [snoc,ih,read _ (by omega),silent _ (by omega)]
    simp [blank]

/-- Every actual hit spells its payload, with silence before a stop,
in a two-frame gap and after the query. -/
theorem spells {w : Word α} {t : ℕ} {p : ℤ} {i : T.Slot} {v : Word β}
    (inside : arrival t p < w.length) (hit : Stored T w t p i v) :
    let h := line T w t p i
    (∀ j, j = 0 ∨ frame t p+1 < j → h j = blank T) ∧
      ∀ n, frame t p < n → output T n h = v := by
  induction t using Nat.strong_induction_on generalizing p i v with
  | ind t ih =>
    let a := command T w t p i
    obtain ⟨u,ref,rfl⟩ := progress T inside hit
    let past := a.1.elim (fun _ => blank T) Prod.snd
    have old : (∀ j, j = 0 ∨ frame t p < j → past j = blank T) ∧
        output T (frame t p) past = u := by
      change a.1.elim _ _ at ref
      unfold past
      cases key : a.1 with
      | none =>
        rw [key,Option.elim_none] at ref
        exact ⟨fun _ _ => rfl,(output_blank T _).trans ref.symm⟩
      | some x =>
        rw [key,Option.elim_some] at ref
        obtain ⟨s,q,j,lt,le,gap,eq,prev⟩ := ref
        obtain ⟨silent,read⟩ := ih s lt (le.trans_lt inside) prev
        rw [Option.elim_some,← eq]
        exact ⟨fun n hn => silent n (by omega),read _ (by omega)⟩
    refine ⟨fun j hj => ?_,fun n lt => ?_⟩
    · change write T _ a j = _
      rw [write,ite_eq_right (by simp;omega)]
      have := old.1 j (by omega)
      unfold past at this
      cases e : a.1 <;> rw [e] at this <;> exact this
    · rw [line,output_write T _ _ a lt past rfl (fun j h => old.1 j (.inr h)),old.2]

theorem earlier_frame (t : ℕ) (p : ℤ) (d : Fin 3) :
    frame t (p+move d) ≤ frame (t+1) p := by
  have := UnitRate.bounds d
  unfold frame
  omega

theorem same {w v : Word α} (pre : w <+: v) {t : ℕ} {p : ℤ}
    (inside : frame t p < w.length) (i : T.Slot) :
    line T v t p i = line T w t p i := by
  suffices data T v t p = data T w t p by rw [line,command,this];rfl
  clear i
  induction t generalizing p with
  | zero =>
    obtain ⟨s,rfl⟩ := pre
    rw [data,data,word_to_config_apply,word_to_config_apply]
    unfold frame at inside
    simp only [List.length_append]
    split_ifs <;> first | rfl | omega | rw [List.getElem_append_left (by omega)]
  | succ t ih =>
    have bank : (fun d => data T v t (p+move d)) = fun d => data T w t (p+move d) :=
      funext fun d => ih ((earlier_frame _ _ d).trans_lt inside)
    rw [data,data,bank]

def project (g : X → Y) (s : memory T (budget T) X) : memory T (budget T) Y :=
  (s.1,s.2.1,fun i => relabel (Prod.map id g) (s.2.2 i))

theorem project_init (g : X → Y) (a : Option α) :
    project T g (init T _ a) = init T _ a := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact funext fun _ => relabel_reduce _ (fun j => j.elim) _

theorem project_update (g : X → Y) (f : Fin 3 → memory T (budget T) X)
    (labels : Fin 3 → T.Slot → X) :
    project T g (update T f labels) =
      update T (fun d => project T g (f d)) (fun d i => g (labels d i)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  apply relabel_reduce
  intro j
  simp only [project]
  split
  · rfl
  · rw [relabel_name];rfl

end CellularAutomata.UniformLocal.Diagonal.History
