import CellularAutomata.proofs.advice_theory.chunks.tape

/-!
# Unary counters and constant windows on a line

One bit at each site suffices for a counter. In particular a simultaneous
copy followed by addition of a fixed stride does not scan the counter.
-/

namespace CellularAutomata.Advice.Unary

variable {A X B : Type}

namespace From

variable {s : X → ℕ} {v : X → ℕ → A}

theorem offset [Alphabet B] {w : X → ℕ → B} (h : From s v w) (i : ℕ) :
    From s v (fun x p => w x (p+i)) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    exact ih.right.congr fun x p => by rw [show p+1+i = p+(i+1) by omega]

theorem increase {n : X → ℕ} (h : From s v (fun x => segment (n x))) (i : ℕ) :
    From s v (fun x => segment (n x+i)) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    refine (ih.gate fun _ l _ _ => l.getD true).congr ?_
    intro x p
    cases p <;> simp [line,segment]; omega

theorem decrease {n : X → ℕ} (h : From s v (fun x => segment (n x))) (i : ℕ) :
    From s v (fun x => segment (n x-i)) := by
  exact (h.offset i).congr fun _ _ => by simp [segment]; omega

theorem window [Alphabet B] {w : X → ℕ → B} (h : From s v w) (k : ℕ) :
    From s v (fun x _ (i : Fin k) => w x i.val) := by
  apply From.pi
  intro i
  exact (h.offset i.val).root.congr fun _ _ => by rw [Nat.zero_add]

end From

def cut (r n : ℕ) : Fin (r+1) := ⟨min r n,by omega⟩

theorem From.cutoff {s : X → ℕ} {v : X → ℕ → A} {n : X → ℕ}
    (h : From s v (fun x => segment (n x))) (r : ℕ) :
    From s v (fun x _ => cut r (n x)) := by
  let pick (a : Fin r → Bool) := Finset.univ.filter fun j => a j = true
  refine ((h.window r).map (fun a => cut r (pick a).card)).congr ?_
  intro x _
  let f (j : Fin r) := j.val
  have eq : (pick (fun j => segment (n x) j.val)).image f = Finset.range (min r (n x)) := by
    ext j
    simp only [Finset.mem_image,pick,Finset.mem_filter,Finset.mem_univ,true_and,segment,
      decide_eq_true_eq,Finset.mem_range,lt_min_iff]
    exact ⟨by rintro ⟨i,lt,rfl⟩; exact ⟨i.isLt,lt⟩,fun a => ⟨⟨j,a.1⟩,a.2,rfl⟩⟩
  have size := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ (show Function.Injective f from Fin.val_injective),
    Finset.card_range] at size
  simp [cut,size]

theorem Built.fixed (n : ℕ) : Built (fun _ => segment n) := by
  have z : Built (fun _ => segment 0) := (From.const false).congr fun _ p => by simp [segment]
  simpa using z.increase n

theorem Built.scale (k : ℕ) : Built (fun b => segment (k*b)) := by
  let row (z : ℕ × ℕ) (p) := (segment z.1 p,segment z.2 p)
  let f (z : ℕ × ℕ) := if 0 < z.1 then (z.1-1,z.2+k) else z
  have start : Built (row ∘ fun b => (b,0)) := (From.input id segment).pair (Built.fixed 0)
  have step : Local row (row ∘ f) := by
    have a : Local row (fun z => segment z.1) := (From.input _ row).map Prod.fst
    have b : Local row (fun z => segment z.2) := (From.input _ row).map Prod.snd
    refine (From.branch (b := fun z => segment z.1 0) a.root
      ((a.decrease 1).pair (b.increase k)) (From.input _ row)).congr ?_
    intro z p
    by_cases h : 0 < z.1 <;> simp [row,f,segment,h]
  have done (b t : ℕ) (le : b ≤ t) (n : ℕ) : f^[t] (b,n) = (0,n+k*b) := by
    induction t generalizing b n with
    | zero => simp [show b = 0 by omega]
    | succ t ih =>
      rw [Function.iterate_succ_apply]
      cases b with
      | zero => exact ih 0 (by omega) n
      | succ b =>
        change f^[t] (b,n+k) = _
        rw [ih b (by omega),Nat.mul_succ]
        congr 1
        omega
  exact (Built.loop (finish := fun b => (0,k*b)) start step 1 (fun b t le => by
    simpa using done b t (by omega) 0)).map Prod.snd

theorem Built.horizon : Built (fun b => segment (4*b-1)) := (Built.scale 4).decrease 1

end CellularAutomata.Advice.Unary
