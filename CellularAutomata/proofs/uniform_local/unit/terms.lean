import CellularAutomata.proofs.uniform_local.unit.labels
import CellularAutomata.proofs.uniform_local.centered.extract
import CellularAutomata.proofs.uniform_local.moving.tape

/-!
# Tight paths in an opaque table

We only need a speed bound on the outer arguments of a transition.
The middle argument can be an arbitrary expression. In a register
containing a height-`t` target cone at time `t`, neither outer argument
can afford to skip a tick.
-/

namespace CellularAutomata.UniformLocal

variable {α β Γ : Type}

def Term.UnitEdges (t : Term α) : Prop :=
  (∃ x, t = .leaf x) ∨ ∃ x c z, t = .node (.leaf x) c (.leaf z)

structure Table.UnitEdges (T : Table α β) : Prop where
  start : ∀ a i, ∃ x, (T.start a).2 i = .leaf x
  step : ∀ d i, ((T.step d).2 i).UnitEdges

namespace UnitRate

open Flat (near)
open Motion (move)

variable {T : Table (Option α) (Option β)} {w : Word α} {y : Word β}
  {t : ℕ} {p : ℤ} {i : T.Slot}

def Hit (T : Table (Option α) (Option β)) (w : Word α)
    (y : Word β) (t : ℕ) (p : ℤ) (i : T.Slot) :=
  ((T.run w t p).2 i).close = tip t y

theorem bounds (d : Fin 3) : -1 ≤ move d ∧ move d ≤ 1 := by unfold move;omega

private def row (T : Table (Option α) (Option β)) (w : Word α) (t : ℕ) (p : ℤ) :=
  near (T.run w t (p-1)) (T.run w t p) (T.run w t (p+1))

private theorem at_dir (T : Table (Option α) (Option β)) (w : Word α) (t : ℕ) (p : ℤ)
    (d : Fin 3) : row T w t p d = T.run w t (p+move d) := by
  fin_cases d <;> simp [row,near,move,sub_eq_add_neg]

private theorem run_step (T : Table (Option α) (Option β)) (w : Word α) (t : ℕ)
    (p : ℤ) (i : T.Slot) : (T.run w (t+1) p).2 i =
      ((T.step fun d => (row T w t p d).1).2 i).fill
        (fun j => (row T w t p j.1).2 j.2) := rfl

theorem height (h : T.UnitEdges) (w : Word α) (t : ℕ) (p : ℤ) (i : T.Slot) :
    ((T.run w t p).2 i).close.height ≤ t := by
  induction t generalizing p i with
  | zero =>
    change (((T.start (word_to_config w p)).2 i).fill Empty.elim).close.height ≤ 0
    obtain ⟨x,eq⟩ := h.start (word_to_config w p) i
    rw [eq]
    cases x with
    | inl => exact le_rfl
    | inr v => exact v.elim
  | succ t ih =>
    rw [run_step]
    rcases h.step (fun d => (row T w t p d).1) i with ⟨x,eq⟩|⟨x,c,z,eq⟩
    · rw [eq]
      cases x with
      | inl => exact Nat.zero_le _
      | inr j =>
        rw [Term.fill,at_dir]
        exact (ih _ _).trans (Nat.le_succ _)
    · rw [eq,Term.fill,Term.close,Term.height]
      apply Nat.succ_le_succ
      cases z with
      | inl => exact Nat.zero_le _
      | inr j =>
        rw [Term.fill,at_dir]
        exact ih _ _

theorem full {A : Advice α β} (h : T.UnitEdges) (cover : T.Covers A) (ne : w ≠ []) :
    ∃ i, Hit T w (A w) (w.length-1) 0 i := by
  obtain ⟨t,p,inside,i,hit⟩ := cover w ne
  have small := height h w t p i
  rw [hit,root,tip_height,advice_len] at small
  rw [root,advice_len,show w.length-1 = t by omega] at hit
  exact ⟨i,by rw [show w.length-1 = t by omega,show (0:ℤ) = p by omega]; exact hit⟩

abbrev Step (T : Table (Option α) (Option β)) :=
  (Fin 3 × T.Slot) × Option β × Option β

def decode (T : Table (Option α) (Option β)) (i : T.Slot) : T.Event → Step T
  | .inl _ => default
  | .inr s =>
    match (T.step fun d => (s d).1).2 i with
    | .node (.leaf (.inr j)) c r =>
      let v := fun k : Fin 3 × T.Slot => (s k.1).2 k.2
      (j,c.edge v,r.edge v)
    | _ => default

variable [Alphabet α] [Alphabet β]

theorem descend (h : T.UnitEdges) (hit : Hit T w y (t+1) p i) (pos : 0 < t) :
    ∃ (l r : Fin 3 × T.Slot),
      Hit T w y.dropLast.dropLast t (p+move l.1) l.2 ∧
      Hit T w y t (p+move r.1) r.2 ∧
      decode T i (T.logCA.comp w (t+1) p) = (l,y.dropLast.getLast?,y.getLast?) := by
  let s := row T w t p
  let f := fun j : Fin 3 × T.Slot => (s j.1).2 j.2
  change (((T.step fun d => (s d).1).2 i).fill f).close = tip (t+1) y at hit
  rw [T.log_succ]
  change ∃ l r, _ ∧ _ ∧ decode T i (.inr (T.summary ∘ s)) = (l,_,_)
  rcases h.step (fun d => (s d).1) i with ⟨x,eq⟩|⟨x,c,z,eq⟩
  · rw [eq] at hit
    cases x with
    | inl => contradiction
    | inr j =>
      have hh : (f j).close.height ≤ t := by
        unfold f s
        rw [at_dir]
        exact height h _ _ _ _
      rw [Term.fill] at hit
      rw [hit,tip_height] at hh
      omega
  rw [eq,Term.fill,Term.close,tip,Term.node.injEq] at hit
  obtain ⟨left,mid,right⟩ := hit
  have literal (a) (v : Word β) (bad : (Term.leaf (.inl a) : Term (Option β ⊕ Empty)).close =
      tip t v) : False := by
    have hh := congrArg Term.height bad
    rw [tip_height] at hh
    exact pos.ne hh
  cases x with
  | inl a => exact (literal a _ left).elim
  | inr l =>
    cases z with
    | inl a => exact (literal a _ right).elim
    | inr r =>
      have first : (f l).close = _ := left
      have last : (f r).close = _ := right
      refine ⟨l,r,?_,?_,?_⟩
      · unfold Hit
        rwa [← at_dir]
      · unfold Hit
        rwa [← at_dir]
      · simp only [decode,Function.comp_apply,Table.summary,Table.map,eq]
        have edge := Term.edge_fill f c
        rw [mid,tip_last] at edge
        exact Prod.ext rfl (Prod.ext edge.symm ((congrArg Term.last last).trans (tip_last _ _)))

theorem right_path (h : T.UnitEdges) (hit : Hit T w y t p i) (s : ℕ) (lo : 0 < s)
    (hi : s ≤ t) : ∃ q j, Hit T w y s q j ∧ q ≤ p+t-s := by
  induction t generalizing p i with
  | zero => omega
  | succ t ih =>
    by_cases eq : s = t+1
    · subst s; exact ⟨p,i,hit,by omega⟩
    obtain ⟨_,r,_,prev,_⟩ := descend h hit (by omega)
    obtain ⟨q,j,good,bound⟩ := ih prev (by omega)
    have := bounds r.1
    exact ⟨q,j,good,by omega⟩

theorem left_path (h : T.UnitEdges) (hit : Hit T w y t p i) (s : ℕ) (lo : 0 < s)
    (hi : s ≤ t) (len : 2*t ≤ y.length ∧ y.length ≤ 2*t+1) :
    ∃ u q j, u <+: y ∧ 2*s ≤ u.length ∧ u.length ≤ 2*s+1 ∧
      Hit T w u s q j ∧ p ≤ q+t-s := by
  induction t generalizing p i y with
  | zero => omega
  | succ t ih =>
    by_cases eq : s = t+1
    · subst s; exact ⟨_,p,i,List.prefix_rfl,len.1,len.2,hit,by omega⟩
    obtain ⟨l,_,prev,_,_⟩ := descend h hit (by omega)
    obtain ⟨u,q,j,pre,a,b,good,bound⟩ := ih prev (by omega)
      (by simp only [List.length_dropLast];omega)
    have := bounds l.1
    exact ⟨u,q,j,(pre.trans (List.dropLast_prefix _)).trans (List.dropLast_prefix _),
      a,b,good,by omega⟩

section Strip

variable {U : Table (Option (Input α)) (Option (Target α Γ))} [Alphabet Γ]
  {m : ℕ} {a b : Ink α m} {v : Word (Target α Γ)}

theorem upper (h : U.UnitEdges) (fixed : Anchors U a b) (pos : 0 < m)
    {j : U.Slot} (hit : Hit U (paint a b w) v t p j)
    (pre : v.map Prod.fst <+: paint a b w)
    (hi : m ≤ t) (len : 2*t ≤ v.length ∧ v.length ≤ 2*t+1) : p ≤ t+2*(m:ℤ) := by
  obtain ⟨u,q,i,sub,low,high,eq,le⟩ := left_path h hit m pos hi len
  have := fixed.left ((sub.map _).trans pre) low high (i := i) eq
  omega

theorem middle {A : Advice (Input α) (Target α Γ)} (h : U.UnitEdges)
    (cover : U.Covers A) (fixed : Anchors U a b) (pos : 0 < m) (long : 2*m ≤ w.length)
    (first : (A (paint a b w)).map Prod.fst = paint a b w) :
    ∃ p i, Hit U (paint a b w) (A (paint a b w)) (w.length/2) p i ∧
      ↑(w.length/2) ≤ p+2*(m:ℤ) := by
  have ne : paint a b w ≠ [] := List.ne_nil_of_length_pos (by rw [length_paint];omega)
  obtain ⟨i,hit⟩ := full h cover ne
  rw [length_paint] at hit
  obtain ⟨p,j,half,_⟩ := right_path h hit (w.length/2) (by omega) (by omega)
  obtain ⟨q,k,edge,le⟩ := right_path h half m pos (by omega)
  have := fixed.right first (by rw [advice_len,length_paint];omega) le_rfl (i := k) edge
  exact ⟨p,j,half,by omega⟩

end Strip

end UnitRate
end CellularAutomata.UniformLocal
