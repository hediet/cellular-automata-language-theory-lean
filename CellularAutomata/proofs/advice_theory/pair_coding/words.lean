import CellularAutomata.proofs.conditional.binary

/-!
# Adjacent pairs and their length-preserving serialization

For an odd word duplicate its last letter only in the input of the
pair advice. The target sees the actual last letter with its advice
and the actual exterior, not a duplicate.
-/

namespace CellularAutomata.PairCoding

open Separation.Blocks CellAutomaton

variable {α β σ : Type}

def pairs : Word α → Word (α × Option α)
  | [] => []
  | [a] => [(a,none)]
  | a :: b :: w => (a,some b) :: pairs w

def duplicate (a : α) := (a,a)

def padded (f : σ → α) (a : σ × Option σ) := (f a.1,f (a.2.getD a.1))

def copies (y : Word β) := expand (y.map duplicate)

theorem size (w : Word α) :
    w.length = 2*(pairs w).length ∨ w.length+1 = 2*(pairs w).length := by
  induction w using pairs.induct with
  | case1 => exact .inl rfl
  | case2 => exact .inr rfl
  | case3 _ _ w ih => simp only [pairs,List.length_cons];omega

theorem pairs_pos {w : Word α} (hne : w ≠ []) : 0 < (pairs w).length := by
  have := List.length_pos_of_ne_nil hne
  have := size w
  omega

theorem padded_map (f : σ → α) (w : Word σ) :
    (pairs (w.map f)).map (padded id) = (pairs w).map (padded f) := by
  induction w using pairs.induct with
  | case1 | case2 => rfl
  | case3 _ _ _ ih => simp only [List.map_cons,pairs,ih];rfl

def serialize (A : Advice (α × α) β) : Advice α β where
  f w := (copies (A ((pairs w).map (padded id)))).take w.length
  len w := by
    rw [List.length_take,copies,length,List.length_map,advice_len,List.length_map]
    have := size w
    omega

theorem serialize_expand (A : Advice (α × α) β) (w : Word (α × α)) :
    serialize A (expand w) = copies (A w) := by
  have eq : (pairs (expand w)).map (padded id) = w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change (padded id (a.1,some a.2)) :: (pairs (expand w)).map (padded id) = a :: w
      rw [ih];rfl
  change (copies (A _)).take _ = _
  rw [eq,List.take_of_length_le (by simp only [copies,length,List.length_map,advice_len];exact le_rfl)]

theorem expand_injective : Function.Injective (expand (α := α)) := by
  intro v w eq
  apply List.ext_getElem
  · have := congrArg List.length eq
    rw [length,length] at this
    omega
  intro i hv hw
  have left := pair v i
  rw [eq,word_to_config_natcast_eq hv,(pair w _).1,(pair w _).2,
    word_to_config_natcast_eq hw] at left
  simpa using Prod.ext (Option.some.inj left.1.symm) (Option.some.inj left.2.symm)

theorem config_pairs (w : Word α) (p : ℤ) :
    word_to_config (pairs w) p =
      (word_to_config w (2*p)).map (fun a => (a,word_to_config w (2*p+1))) := by
  by_cases pos : 0 ≤ p
  · lift p to ℕ using pos
    rw [show (2:ℤ)*p = ↑(2*p) by omega,show (↑(2*p):ℤ)+1 = ↑(2*p+1) by omega,
      lookup,lookup,lookup]
    induction p generalizing w with
    | zero =>
      match w with
      | [] | [_] | _::_::_ => rfl
    | succ p ih =>
      rw [Nat.mul_succ]
      match w with
      | [] | [_] => simp [pairs]
      | _::_::w => exact ih w
  simp only [word_to_config_apply,dite_eq_right (by omega : ¬(0 ≤ p ∧ p < (pairs w).length)),
    dite_eq_right (by omega : ¬(0 ≤ 2*p ∧ 2*p < w.length)),Option.map_none]

abbrev Annotated (σ β : Type) := (σ × Option σ) × β

def first (s : Annotated σ β) := (s.1.1,s.2)

def second (s : Annotated σ β) := s.1.2.map (·,s.2)

def paint (w : Word σ) (y : Word β) := w ⨂ (copies y).take w.length

private theorem lanes (w : Word σ) (y : Word β) (p : ℕ) :
    ((pairs w ⨂ y)[p]?).map first = (paint w y)[2*p]? ∧
    ((pairs w ⨂ y)[p]?).bind second = (paint w y)[2*p+1]? := by
  induction p generalizing w y with
  | zero =>
    match w,y with
    | [],_ | [_],[] | [_],_::_ | _::_::_,[] | _::_::_,_::_ => exact ⟨rfl,rfl⟩
  | succ p ih =>
    rw [Nat.mul_succ]
    match w,y with
    | [],_ | [_],[] | [_],_::_ | _::_::_,[] => simp [pairs,paint,copies,expand]
    | _::_::w,_::y => exact ih w y

theorem config_paint (w : Word σ) (y : Word β) (p : ℤ) :
    (word_to_config (pairs w ⨂ y) p).map first = word_to_config (paint w y) (2*p) ∧
    (word_to_config (pairs w ⨂ y) p).bind second = word_to_config (paint w y) (2*p+1) := by
  by_cases pos : 0 ≤ p
  · lift p to ℕ using pos
    rw [show (2:ℤ)*p = ↑(2*p) by omega,show (↑(2*p):ℤ)+1 = ↑(2*p+1) by omega,
      lookup,lookup,lookup]
    exact lanes w y p
  simp only [word_to_config_apply,dite_eq_right (by omega :
    ¬(0 ≤ p ∧ p < (pairs w ⨂ y).length)),dite_eq_right (by omega :
    ¬(0 ≤ 2*p ∧ 2*p < (paint w y).length)),dite_eq_right (by omega :
    ¬(0 ≤ 2*p+1 ∧ 2*p+1 < (paint w y).length)),Option.map_none,Option.bind_none,
    and_self]

theorem painted_length (w : Word σ) {y : Word β} (len : y.length = (pairs w).length) :
    (paint w y).length = w.length := by
  rw [paint,List.length_zip,List.length_take,copies,length,List.length_map,len]
  have := size w
  omega

end CellularAutomata.PairCoding
