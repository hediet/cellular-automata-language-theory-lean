import CellularAutomata.proofs.uniform_local.packing.layout
import CellularAutomata.proofs.uniform_local.packing.script

/-!
# A physical fan of bounded depth

At each leaf attach a different script. The upper addresses are
shared even when verification produces unequal numbers of repairs.
The leaf cost is charged exactly once, not once per nesting level.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

variable {α β : Type}

namespace Script

theorem charge {l : List β} {f : β → Script α} (k : ℕ) (b : β → List ℕ)
    (le : ∀ x ∈ l, (f x).size+1 ≤ k+(b x).sum) :
    (each l f).size ≤ l.length*k+(l.flatMap b).sum := by
  rw [size_each]
  induction l with
  | nil => simp
  | cons x l ih =>
    have first := le x (by simp)
    have step := ih fun i hi => le i (by simp [hi])
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,List.flatMap_cons,
      List.sum_append]
    omega

theorem bounded {l : List β} {f : β → Script α} (k : ℕ)
    (le : ∀ x ∈ l, (f x).size+1 ≤ k) : (each l f).size ≤ l.length*k := by
  have empty : (l.flatMap fun _ => ([] : List ℕ)) = [] := by
    clear le
    induction l <;> simp_all
  simpa only [empty,List.sum_nil,Nat.add_zero] using charge (l := l) (f := f) k (fun _ => []) le

end Script

namespace Fan

open Script

theorem unique (k : ℕ) : (names k).Nodup := by
  induction k with
  | zero => simp [names]
  | succ k ih =>
    have inj (b : Bool) : Function.Injective (List.cons b) := fun _ _ e => (List.cons.inj e).2
    rw [names,List.nodup_append']
    refine ⟨ih.map (inj _),ih.map (inj _),?_⟩
    rintro w a b
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
    simp at b

def prefixes (k : ℕ) := (List.range (k+1)).flatMap names

@[simp] theorem mem_prefixes {k : ℕ} {ds : Word Bool} :
    ds ∈ prefixes k ↔ ds.length ≤ k := by
  simp [prefixes]

theorem unique_prefixes (k : ℕ) : (prefixes k).Nodup := by
  induction k with
  | zero => simp [prefixes,names]
  | succ k ih =>
    rw [prefixes,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    refine List.nodup_append'.mpr ⟨ih,unique _,fun v h g => ?_⟩
    have : v.length ≤ k := mem_prefixes.mp h
    have := mem.mp g
    omega

theorem count_prefixes (k : ℕ) : (prefixes k).length ≤ 2*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [prefixes,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.length_append,length,pow_succ]
    unfold prefixes at ih
    omega

variable (f : Bool → α)

def tree : ℕ → ℕ → (Word Bool → Script α) → Script α
  | 0,k,g => each (names k) fun u => seq (write (u.map f)) (g u)
  | a+1,k,g =>
    let j := Nat.log 2 k
    each (names (k-j)) fun u =>
      seq (write (u.map f)) (tree a j (fun v => g (u ++ v)))

theorem tree_depth (a k : ℕ) (g : Word Bool → Script α) {d : ℕ}
    (le : ∀ w, w.length = k → (g w).depth ≤ d) : (tree f a k g).depth ≤ d+a+1 := by
  induction a generalizing k g with
  | zero =>
    apply depth_each
    exact fun u hu => max_le (Nat.zero_le _) (le u (mem.mp hu))
  | succ a ih =>
    rw [tree]
    apply depth_each
    intro u hu
    refine max_le (Nat.zero_le _) (ih _ _ ?_)
    intro v hv
    apply le
    rw [List.length_append,mem.mp hu,hv,Nat.sub_add_cancel (Nat.log_le_self ..)]

theorem tree_visit (a k : ℕ) (g : Word Bool → Script α) (x : Word α) :
    (tree f a k g).visit x = (x,(names k).flatMap fun w => ((g w).visit (x ++ w.map f)).2) := by
  induction a generalizing k g x with
  | zero => simp [tree,visit_each,visit]
  | succ a ih =>
    let j := Nat.log 2 k
    have split := parts (k-j) j
    rw [Nat.sub_add_cancel (Nat.log_le_self ..)] at split
    conv => rhs; rw [← split]
    simp only [tree,visit_each,visit,ih,List.nil_append,List.flatMap_assoc,
      List.flatMap_map,List.map_append,List.append_assoc,j]

theorem tree_size (a k : ℕ) (g : Word Bool → Script α) :
    (tree f a k g).size ≤ sites a k + ((names k).map fun w => (g w).size).sum := by
  induction a generalizing k g with
  | zero =>
    rw [tree,sites,← Fan.length]
    have upper := charge (l := names k) (f := fun u => seq (write (u.map f)) (g u))
      (k+3) (fun u => [(g u).size]) (by
        intro u hu
        simp [Script.size,mem.mp hu])
    simpa only [← List.map_eq_flatMap] using upper
  | succ a ih =>
    let j := Nat.log 2 k
    have split := parts (k-j) j
    rw [Nat.sub_add_cancel (Nat.log_le_self ..)] at split
    conv => rhs; arg 2; rw [← split,List.map_flatMap]
    rw [tree,sites]
    dsimp only
    rw [← Fan.length]
    refine charge _ _ ?_
    intro u hu
    have sub := ih j (fun v => g (u ++ v))
    simp only [Script.size,List.length_map,mem.mp hu,List.map_map,Function.comp_def,j] at *
    omega

theorem cost (a k : ℕ) (g : Word Bool → Script α) :
    (tree f a k g).size ≤ sites a k + ∑ u ∈ (names k).toFinset, (g u).size := by
  rw [List.sum_toFinset _ (unique k)]
  exact tree_size ..

variable (key : β → Word Bool) (l : List β) (g : β → Script α)

def group (u : Word Bool) := each (l.filter fun b => decide (key b = u)) g

theorem group_depth {d : ℕ} (fits : ∀ b ∈ l, (g b).depth ≤ d) (u : Word Bool) :
    (group key l g u).depth ≤ d+1 :=
  depth_each fun b h => fits b (List.mem_filter.mp h).1

theorem group_size (a k w : ℕ) (fits : ∀ b ∈ l, (g b).size+1 ≤ w) :
    (tree f a k (group key l g)).size ≤ sites a k + l.length*w := by
  let blocks := (names k).toFinset
  let len (s : List β) (u : Word Bool) := (s.filter fun b => decide (key b = u)).length
  have count (s : List β) : ∑ u ∈ blocks, len s u ≤ s.length := by
    induction s with
    | nil => simp [len]
    | cons b s ih =>
      have cons (u) : len (b :: s) u = len s u + if key b = u then 1 else 0 := by
        by_cases eq : key b = u <;> simp [len,eq]
      simp only [cons,Finset.sum_add_distrib,Finset.sum_ite_eq,List.length_cons]
      split <;> omega
  refine (cost ..).trans (Nat.add_le_add_left ?_ _)
  refine le_trans ?_ (Nat.mul_le_mul_right w (count l))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun u _ => Script.bounded w fun b h => fits b (List.mem_filter.mp h).1

theorem group_visit (a k : ℕ) (x w : Word α) :
    w ∈ ((tree f a k (group key l g)).visit x).2 ↔
      ∃ b ∈ l, (key b).length = k ∧ w ∈ ((g b).visit (x ++ (key b).map f)).2 := by
  rw [tree_visit]
  simp only [group,visit_each,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,mem]
  constructor
  · rintro ⟨u,h,b,⟨hb,rfl⟩,found⟩
    exact ⟨_,hb,h,found⟩
  rintro ⟨b,hb,le,found⟩
  exact ⟨_,le,b,⟨hb,rfl⟩,found⟩

end Fan
end CellularAutomata.UniformLocal.Pace.Packing
