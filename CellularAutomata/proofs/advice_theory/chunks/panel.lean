import CellularAutomata.proofs.advice_theory.chunks.diagonal
import CellularAutomata.proofs.advice_theory.chunks.tracks

/-!
# Adjacent panels on a streaming layout

Each cell gets one input per row. A finite bus moves to the right
within the row; both old neighbours are also available. A panel must
work for arbitrary neighbours outside it. Panels concatenate without
an extra tick, even when their internal clocks differ.
-/

namespace CellularAutomata.Advice.Unary

structure Panel (X Y Q O : Type) where
  step : X → Y → Option Q → Q → Option Q → Q × Y
  read : Q → Option O

namespace Panel

variable {X Y Q O : Type} (M : Panel X Y Q O)

structure Tick (x : Word X) (u v : Word Q) (f : ℕ → Y) : Prop where
  old : u.length = x.length
  new : v.length = x.length
  here : ∀ i (h : i < x.length) l r,
    (0 < i → l = u[i-1]?) → (i+1 < x.length → r = u[i+1]?) →
    M.step x[i] (f i) l (u[i]'(by omega)) r = (v[i]'(by omega),f (i+1))

def Runs (x : ℕ → Word X) (init : Word Q) (T : ℕ) (out : Word O) : Prop :=
  ∀ y : ℕ → Y, ∃ (w : ℕ → Word Q) (f : ℕ → ℕ → Y),
    w 0 = init ∧ (∀ t, f t 0 = y t) ∧ (∀ t, M.Tick (x t) (w t) (w (t+1)) (f t)) ∧
    (w T).filterMap M.read = out ∧ ∀ t, T ≤ t → (w t).map M.read = (w T).map M.read

variable {M} {x z : ℕ → Word X} {a b : Word Q} {u v : Word O} {T : ℕ}

theorem Tick.append {x z : Word X} {a' b' : Word Q} {f g : ℕ → Y}
    (h : M.Tick x a a' f) (k : M.Tick z b b' g) (eq : f x.length = g 0) :
    M.Tick (x ++ z) (a ++ b) (a' ++ b') (fun i => if i < x.length then f i else g (i-x.length)) := by
  have ha := h.old
  have hb := k.old
  have hu := h.new
  have hv := k.new
  refine ⟨by simp [ha,hb],by simp [hu,hv],?_⟩
  intro i hi l r left right
  rw [List.length_append] at hi right
  by_cases lt : i < x.length
  · rw [List.getElem_append_left lt,List.getElem_append_left (by omega : i < a.length),
      List.getElem_append_left (by omega : i < a'.length),ite_eq_left lt]
    rw [h.here i lt l r (fun pos => (left pos).trans (List.getElem?_append_left (by omega)))
      (fun more => (right (by omega)).trans (List.getElem?_append_left (by omega)))]
    split
    · rfl
    · rw [show i+1 = x.length by omega,Nat.sub_self,eq]
  have step := k.here (i-x.length) (by omega) l r (fun pos => by
    rw [left (by omega),List.getElem?_append_right (by omega)]
    congr 1; omega) (fun more => by
    rw [right (by omega),List.getElem?_append_right (by omega)]
    congr 1; omega)
  rw [List.getElem_append_right (by omega : x.length ≤ i),
    List.getElem_append_right (by omega : a.length ≤ i),
    List.getElem_append_right (by omega : a'.length ≤ i),ite_eq_right lt,
    ite_eq_right (by omega : ¬i+1 < x.length),show i+1-x.length = i-x.length+1 by omega]
  simpa only [ha,hu] using step

theorem Runs.append (h : M.Runs x a T u) (k : M.Runs z b T v) :
    M.Runs (fun t => x t ++ z t) (a ++ b) T (u ++ v) := by
  intro y
  obtain ⟨l,f,hl,fi,lf,lo,ls⟩ := h y
  obtain ⟨r,g,hr,gi,rg,ro,rs⟩ := k (fun t => f t (x t).length)
  refine ⟨fun t => l t ++ r t, fun t i => if i < (x t).length then f t i else g t (i-(x t).length),
    by simp [hl,hr],?_,fun t => (lf t).append (rg t) (gi t).symm,
    by simp only [List.filterMap_append,lo,ro],?_⟩
  · intro t
    dsimp only
    split
    · exact fi t
    · rw [Nat.zero_sub,gi,show (x t).length = 0 by omega,fi]
  intro t le
  simp only [List.map_append,ls t le,rs t le]

theorem Runs.blank (M : Panel X Y Q O) (T : ℕ) : M.Runs (fun _ => []) [] T [] := by
  intro y
  exact ⟨fun _ => [],fun t _ => y t,rfl,fun _ => rfl,fun _ => ⟨rfl,rfl,by simp⟩,rfl,fun _ _ => rfl⟩

theorem Runs.mono (h : M.Runs x a T u) {N : ℕ} (le : T ≤ N) : M.Runs x a N u := by
  intro y
  obtain ⟨l,f,hl,fi,lf,lo,ls⟩ := h y
  refine ⟨l,f,hl,fi,lf,?_,fun t ht => (ls t (le.trans ht)).trans (ls N le).symm⟩
  simpa only [List.filterMap_map,Function.id_comp,lo] using
    congrArg (List.filterMap id) (ls N le)

theorem Runs.many {I : Type} (l : List I) {x : I → ℕ → Word X} {a : I → Word Q} {u : I → Word O}
    (h : ∀ i ∈ l, M.Runs (x i) (a i) T (u i)) :
    M.Runs (fun t => l.flatMap fun i => x i t) (l.flatMap a) T (l.flatMap u) := by
  induction l with
  | nil => exact .blank M T
  | cons i l ih =>
    exact (h i (by simp)).append (ih fun j hj => h j (by simp [hj]))

end Panel
end CellularAutomata.Advice.Unary
