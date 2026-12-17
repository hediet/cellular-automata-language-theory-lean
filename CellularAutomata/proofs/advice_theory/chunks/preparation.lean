import CellularAutomata.proofs.advice_theory.packet_restarts.equivalence

/-!
# A variable number of letters per position

A two-stage machine emits one symbol per position. Interpret each symbol
as a fixed, possibly empty word. The only length requirement is on the
concatenation. To pack it, count output letters modulo `q` on the forward
trace. A backward scan has enough room to pick up an entire packet, even
if its letters are separated by arbitrarily many empty chunks.
-/

namespace CellularAutomata

def Advice.IsChunked {α Γ : Type} [Alphabet α] [Alphabet Γ] (A : Advice α Γ) : Prop :=
  ∃ (X : Type) (_ : Alphabet X) (T : TwoStageAdvice α X) (emit : X → Word Γ),
    ∀ w, (T.advice w).flatMap emit = A w

namespace Chunks

open CellAutomaton FiniteStateTransducer

variable {X Γ : Type} {q : ℕ}

abbrev Packet (q : ℕ) (Γ : Type) := Fin q → Option Γ

def block (q : ℕ) (y : Word Γ) (i : ℕ) : Packet q Γ := fun j => y[i+j.val]?

def start (f : X → Word Γ) (x : Word X) (j : ℕ) :=
  ((x.take j).flatMap f).length

theorem start_succ (f : X → Word Γ) (x : Word X) {j : ℕ} (hj : j < x.length) :
    start f x (j+1) = start f x j + (f x[j]).length := by
  rw [start,List.take_succ_eq_append_getElem hj,List.flatMap_append,List.flatMap_singleton,
    List.length_append]
  rfl

variable [NeZero q] [Alphabet X] [Alphabet Γ] (f : X → Word Γ)

private def counter (q : ℕ) [NeZero q] : CArtTransducer X (X × Fin q) where
  Q := Option X × Fin q
  embed a := (a,0)
  δ _ c r := (r.1,⟨(c.2.val + (f (c.1.getD default)).length) % q,
    Nat.mod_lt _ (NeZero.pos _)⟩)
  project c := (c.1.getD default,c.2)

omit [Alphabet Γ] in
private theorem counted (x : Word X) {j : ℕ} (hj : j < x.length) :
    ((counter f q).trace_rt x)[j]'(by simpa) =
      (x[j],⟨start f x j % q,Nat.mod_lt _ (NeZero.pos _)⟩) := by
  have shift (t : ℕ) (p : ℤ) :
      ((counter f q).nextt x t p).1 = word_to_config x (p+t) := by
    induction t generalizing p with
    | zero => rw [Nat.cast_zero,add_zero]; rfl
    | succ t ih =>
      rw [nextt_succ,next_apply]
      exact (ih (p+1)).trans (by rw [show p+1+t = p+↑(t+1 : ℕ) by omega])
  have here (i : ℕ) (hi : i < x.length) :
      ((counter f q).nextt x i 0).1 = some x[i] := by
    rw [shift,zero_add,word_to_config_natcast_eq hi]
  have residue : ((counter f q).nextt x j 0).2.val = start f x j % q := by
    induction j with
    | zero => simp [counter,start,embed_config]
    | succ j ih =>
      have h := Nat.lt_of_succ_lt hj
      rw [nextt_succ,next_apply,start_succ f x h]
      change (((counter f q).nextt x j 0).2.val +
        (f (((counter f q).nextt x j 0).1.getD default)).length) % q = _
      rw [ih h,here j h,Nat.mod_add_mod]; rfl
  simp only [trace_rt,List.getElem_map,List.getElem_range]
  exact Prod.ext (congrArg (fun a : Option X => a.getD default) (here j hj)) (Fin.ext residue)

open Classical in
private noncomputable def offset (r : Fin q) (m : ℕ) : Option ℕ :=
  if h : ∃ i, i < m ∧ (r.val+i) % q = 0 then some h.choose else none

omit [NeZero q] in
private theorem offset_spec (r : Fin q) (m : ℕ) :
    (offset r m = none ∧ ∀ i < m, (r.val+i) % q ≠ 0) ∨
    ∃ i, offset r m = some i ∧ i < m ∧ (r.val+i) % q = 0 := by
  unfold offset
  split
  next h => exact .inr ⟨_,rfl,h.choose_spec⟩
  next h => exact .inl ⟨rfl,fun i hi eq => h ⟨i,hi,eq⟩⟩

private def read (u : Word Γ) (tail : Packet q Γ) (k : ℕ) :=
  if h : k < u.length then some u[k]
  else if h : k - u.length < q then tail ⟨_,h⟩ else none

omit [NeZero q] [Alphabet Γ] in
private theorem read_at (u v : Word Γ) (k : ℕ) (hk : k < u.length + q) :
    read u (block q v 0) k = (u ++ v)[k]? := by
  unfold read
  split
  next h => rw [List.getElem?_append_left h,List.getElem?_eq_getElem h]
  next h =>
    rw [dite_eq_left (by omega),List.getElem?_append_right (by omega)]
    simp [block]

private noncomputable def scanner (q : ℕ) [NeZero q] :
    FiniteStateTransducer (X × Fin q) (Option (Packet q Γ)) where
  Q := Packet q Γ × Option (Packet q Γ)
  q0 := (block q [] 0,none)
  δ s a :=
    let atIndex := read (f a.1) s.1
    (fun j => atIndex j.val,(offset a.2 (f a.1).length).map fun i j => atIndex (i+j.val))
  f := Prod.snd

omit [Alphabet X] in
private theorem suffix (v : Word (X × Fin q)) :
    ((scanner f q).scanr_reduce v).1 = block q ((v.map Prod.fst).flatMap f) 0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [scanr_reduce_cons]
    funext i
    change read (f a.1) ((scanner f q).scanr_reduce v).1 i.val = _
    rw [ih,read_at _ _ _ (by omega)]
    simp [block]

noncomputable def prepare (q : ℕ) [NeZero q] : TwoStageAdvice X (Option (Packet q Γ)) :=
  ⟨_,counter f q,scanner f q⟩

theorem prepare_at (x : Word X) {j : ℕ} (hj : j < x.length) :
    let a := ((prepare f q).advice x)[j]'(by simpa)
    (a = none ∧ ∀ i < (f x[j]).length, (start f x j+i) % q ≠ 0) ∨
    ∃ i, a = some (block q (x.flatMap f) (start f x j+i)) ∧
      i < (f x[j]).length ∧ (start f x j+i) % q = 0 := by
  let v := (counter f q).trace_rt x
  have raw : v.map Prod.fst = x := by
    apply List.ext_getElem (by simp [v])
    intro i _ hi
    rw [List.getElem_map,counted f x hi]
  have tail : ((scanner f q).scanr_reduce (v.drop (j+1))).1 =
      block q ((x.drop (j+1)).flatMap f) 0 := by
    rw [suffix,List.map_drop,raw]
  have h := scanr_get'_eq1 (M := scanner f q) v ⟨j,by simpa [v]⟩
  simp only [Fin.getElem_fin] at h
  dsimp only
  change ((scanner f q).scanr v)[j]'_ = none ∧ _ ∨
    ∃ i, ((scanner f q).scanr v)[j]'_ = _ ∧ _
  rw [h]
  have letter : v[j]'(by simpa [v]) =
      (x[j],⟨start f x j % q,Nat.mod_lt _ (NeZero.pos _)⟩) := counted f x hj
  rw [letter]
  let r : Fin q := ⟨start f x j % q,Nat.mod_lt _ (NeZero.pos _)⟩
  change ((offset r (f x[j]).length).map _ = none ∧ _) ∨
    ∃ i, (offset r (f x[j]).length).map _ = _ ∧ _
  have mod (i : ℕ) : (r.val+i) % q = (start f x j+i) % q := Nat.mod_add_mod ..
  rcases offset_spec r (f x[j]).length with ⟨no,hn⟩|⟨i,yes,hi,eq⟩
  · exact .inl ⟨by rw [no]; rfl,fun i h => (mod i) ▸ hn i h⟩
  refine .inr ⟨i,?_,hi,(mod i).symm.trans eq⟩
  rw [yes,Option.map_some]
  apply congrArg some
  funext d
  change read (f x[j]) ((scanner f q).scanr_reduce (v.drop (j+1))).1 (i+d.val) = _
  rw [tail,read_at _ _ _ (by omega)]
  have split : x.flatMap f = (x.take j).flatMap f ++
      (f x[j] ++ (x.drop (j+1)).flatMap f) := by
    simpa only [List.flatMap_append,List.drop_eq_getElem_cons hj,List.flatMap_cons] using
      (congrArg (List.flatMap f) (List.take_append_drop j x)).symm
  symm
  rw [block,split,List.getElem?_append_right (by unfold start;omega)]
  congr 1
  unfold start
  omega

end Chunks
end CellularAutomata
