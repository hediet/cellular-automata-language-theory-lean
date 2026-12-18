import CellularAutomata.proofs.uniform_local.pace.diagonal

/-!
# A finite summary of the diagonal search

`X` is an arbitrary finite set of names for registers on earlier
diagonals. No location is encoded in a name unless the naming machine
actually supplies it. A successful search returns a name and the
remaining letters, or all the letters if it reaches a literal.
-/

namespace CellularAutomata.UniformLocal.Diagonal

variable {β X R : Type} {k : ℕ}

abbrev Block (k : ℕ) (β : Type) := Σ n : Fin (k+1), Fin n.val → β

def pack (k : ℕ) (v : Word β) : Block k β :=
  ⟨⟨(v.take k).length,by simp⟩,(v.take k).get⟩

def unpack (b : Block k β) : Word β := List.ofFn b.2

theorem length_unpack (b : Block k β) : (unpack b).length ≤ k := by
  rw [unpack,List.length_ofFn]
  exact Nat.le_of_lt_succ b.1.isLt

@[simp] theorem unpack_pack (k : ℕ) (v : Word β) : unpack (pack k v) = v.take k :=
  List.ofFn_get _

abbrev Answer (k : ℕ) (β X : Type) := Option X × Block (2*k+1) β

def Solves (P : X → Word β → Prop) (v : Word β) (a : Answer k β X) :=
  ∃ u, a.1.elim (u = []) (fun x => P x u) ∧ u ++ unpack a.2 = v

theorem Solves.mono {P Q : X → Word β → Prop} {v : Word β} {a : Answer k β X}
    (h : Solves P v a) (weaken : ∀ x u, P x u → Q x u) : Solves Q v a := by
  obtain ⟨u,ref,eq⟩ := h
  refine ⟨u,?_,eq⟩
  cases e : a.1 <;> rw [e] at ref
  · exact ref
  · exact weaken _ _ ref

private def add (a : Answer k β X) (z : Word β) : Answer k β X :=
  (a.1,pack _ (unpack a.2 ++ z))

private theorem Solves.add {P : X → Word β → Prop} {v : Word β} {a : Answer k β X}
    (h : Solves P v a) (z : Word β) (size : (unpack a.2).length + z.length ≤ 2*k+1) :
    Solves P (v ++ z) (Diagonal.add a z) := by
  obtain ⟨u,ref,rfl⟩ := h
  exact ⟨u,ref,by simp [Diagonal.add,List.take_of_length_le
    (show (unpack a.2 ++ z).length ≤ 2*k+1 by simpa)]⟩

/-- Keep one answer for each available depth. The short payload is for
stopping the search even on an arbitrarily tall, nearly empty cone. -/
abbrev Summary (k : ℕ) (β X : Type) :=
  Option β × Block (2*k+1) β × (Fin (k+1) → Option (Answer k β X))

def finish (s : Summary k β X) : Answer k β X :=
  (s.2.2 (Fin.last k)).getD (none,s.2.1)

def literal (a : Option β) : Summary k β X :=
  (a,pack _ a.toList,fun _ => some (none,pack _ a.toList))

def name (x : X) (s : Summary k β X) : Summary k β X :=
  (s.1,s.2.1,fun _ => some (some x,pack _ []))

/-- Prefer the middle whenever there is room. In particular a stationary
middle chain is never displaced by an equally usable side reference. -/
def join (l m r : Summary k β X) : Summary k β X :=
  (r.1,pack _ (unpack l.2.1 ++ m.1.toList ++ r.1.toList),fun b =>
    if b.val = 0 then none else
      let j : Fin (k+1) := ⟨b.val-1,by omega⟩
      match m.2.2 j with
      | some a => some (add a r.1.toList)
      | none => (l.2.2 j).map fun a => add a (m.1.toList ++ r.1.toList))

def reduce (f : R → Summary k β X) : Term (Option β ⊕ R) → Summary k β X
  | .leaf (.inl a) => literal a
  | .leaf (.inr i) => f i
  | .node l m r => join (reduce f l) (reduce f m) (reduce f r)

section Rename

variable {Y : Type} (g : X → Y)

def rename (a : Answer k β X) : Answer k β Y := (a.1.map g,a.2)

def relabel (s : Summary k β X) : Summary k β Y :=
  (s.1,s.2.1,fun b => (s.2.2 b).map (rename g))

theorem relabel_finish (s : Summary k β X) : rename g (finish s) = finish (relabel g s) := by
  unfold finish relabel
  dsimp only
  cases s.2.2 (Fin.last k) <;> rfl

theorem relabel_name (x : X) (s : Summary k β X) :
    relabel g (name x s) = name (g x) (relabel g s) := rfl

private theorem relabel_join (l m r : Summary k β X) :
    relabel g (join l m r) = join (relabel g l) (relabel g m) (relabel g r) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext b
  simp only [relabel,join]
  split
  · rfl
  · cases m.2.2 ⟨b.val-1,by omega⟩ <;> cases l.2.2 ⟨b.val-1,by omega⟩ <;> rfl

theorem relabel_reduce {f : R → Summary k β X} {h : R → Summary k β Y}
    (eq : ∀ i, relabel g (f i) = h i) (t : Term (Option β ⊕ R)) :
    relabel g (reduce f t) = reduce h t := by
  induction t with
  | leaf a => cases a with
    | inl => rfl
    | inr i => exact eq i
  | node l m r hl hm hr => rw [reduce,relabel_join,hl,hm,hr,reduce]

theorem reduce_fill (h : R → Summary k β Y) (σ : R → R) (t : Term (Option β ⊕ R)) :
    reduce h (t.fill (fun j => .leaf (.inr (σ j)))) = reduce (h ∘ σ) t := by
  induction t with
  | leaf a => cases a <;> rfl
  | node l m r hl hm hr => rw [Term.fill,reduce,hl,hm,hr,reduce]

end Rename

theorem middle_first {F : R → Prop} {u : Term (Option β ⊕ R)} (h : u.follows F)
    (g : R → Summary k β X) (Q : X → Prop)
    (ok : ∀ i, F i → ∀ b, ∃ a, (g i).2.2 b = some a ∧ ∀ x, a.1 = some x → Q x)
    (b : Fin (k+1)) (room : middle u ≤ b.val) :
    ∃ a, (reduce g u).2.2 b = some a ∧ ∀ x, a.1 = some x → Q x := by
  induction u generalizing b with
  | leaf x =>
    cases x with
    | inl => exact ⟨_,rfl,fun _ e => nomatch e⟩
    | inr i => exact ok i h b
  | node l m r _ ih _ =>
    rw [middle] at room
    let j : Fin (k+1) := ⟨b.val-1,by omega⟩
    obtain ⟨a,eq,good⟩ := ih h j (by unfold j;dsimp;omega)
    unfold j at eq
    exact ⟨add a (reduce g r).1.toList,by simp only
      [reduce,join,ite_eq_right (show b.val ≠ 0 by omega),eq],good⟩

structure Valid (P : X → Word β → Prop) (t : Term (Option β)) (c : ℕ)
    (s : Summary k β X) : Prop where
  last : s.1 = t.last
  short : unpack s.2.1 = t.payload.take (2*k+1)
  found : ∀ b, (s.2.2 b).isSome ↔ c ≤ b.val
  read : ∀ {h v}, t = tip h v → v.length ≤ h+1 →
    ∀ b a, s.2.2 b = some a → Solves P v a ∧ (unpack a.2).length ≤ 2*b.val+1

variable {P Q : X → Word β → Prop} {t : Term (Option β)} {c : ℕ} {s : Summary k β X}

theorem Valid.finish (valid : Valid P t c s) {h v} (hit : t = tip h v)
    (fits : v.length ≤ h+1) (bound : 2*k < v.length → c ≤ k) :
    Solves P v (Diagonal.finish s) := by
  unfold Diagonal.finish
  cases eq : s.2.2 (Fin.last k) with
  | some a => exact (valid.read hit fits _ _ eq).1
  | none =>
    have small : v.length ≤ 2*k := by
      by_contra! long
      have := (valid.found (Fin.last k)).mpr (bound long)
      simp [eq] at this
    refine ⟨[],rfl,?_⟩
    change [] ++ unpack s.2.1 = v
    rw [List.nil_append,valid.short,hit,tip_payload _ _ (by omega),List.take_of_length_le (by omega)]

theorem Valid.mono (valid : Valid P t c s) (weaken : ∀ x u, P x u → Q x u) :
    Valid Q t c s :=
  ⟨valid.last,valid.short,valid.found,fun hit fits b a eq =>
    (valid.read hit fits b a eq).imp_left (fun sol => sol.mono weaken)⟩

theorem Valid.name (valid : Valid P t c s) (x : X)
    (ok : ∀ {h v}, t = tip h v → v.length ≤ h+1 → Q x v) :
    Valid Q t 0 (Diagonal.name x s) := by
  refine ⟨valid.last,valid.short,by simp [Diagonal.name],?_⟩
  intro _ v hit fits b a eq
  cases eq
  exact ⟨⟨v,ok hit fits,by simp⟩,by simp⟩

private theorem good_literal (P : X → Word β → Prop) (k : ℕ) (a : Option β) :
    Valid P (.leaf a) 0 (literal (k := k) a) := by
  refine ⟨rfl,unpack_pack _ _,by simp [literal],?_⟩
  rintro (_|h) v hit fits b out eq
  · cases eq
    have pay := congrArg Term.payload hit
    rw [Term.payload,tip_payload _ _ (by omega)] at pay
    simp only [unpack_pack,pay,List.take_of_length_le (show v.length ≤ 2*k+1 by omega)]
    exact ⟨⟨[],rfl,by simp;omega⟩,by omega⟩
  · contradiction

private theorem snoc (v : Word β) : v.dropLast ++ v.getLast?.toList = v := by
  rw [List.dropLast_eq_take,List.take_append_getLast?]

private theorem good_join {l m r : Term (Option β)} {a b e : ℕ}
    {x y z : Summary k β X}
    (hl : Valid P l a x) (hm : Valid P m b y) (hr : Valid P r e z) :
    Valid P (.node l m r) (min a b+1) (join x y z) := by
  refine ⟨hr.last,?_,?_,?_⟩
  · simp only [join,unpack_pack,hl.short,hm.last,hr.last,Term.payload,List.append_assoc]
    by_cases long : 2*k+1 ≤ l.payload.length
    · rw [List.take_append_of_le_length (by simp;omega),List.take_take,min_self,
        List.take_append_of_le_length long]
    · rw [List.take_of_length_le (Nat.le_of_not_ge long)]
  · intro u
    unfold join
    dsimp only
    split
    · simp_all
    next nz =>
      let j : Fin (k+1) := ⟨u.val-1,by omega⟩
      have mid := hm.found j
      cases eq : y.2.2 j <;> rw [eq] at mid
      · simp only [Option.isSome_none,Bool.false_eq_true,false_iff] at mid
        simp only [Option.isSome_map,hl.found]
        unfold j at mid;dsimp at mid;omega
      · simp only [Option.isSome_some,true_iff] at mid ⊢
        unfold j at mid;dsimp at mid;omega
  · rintro (_|h) v hit fits u out eq
    · contradiction
    rw [tip,Term.node.injEq] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    have one : v.getLast?.toList.length ≤ 1 := by simp
    have two : v.dropLast.getLast?.toList.length ≤ 1 := by simp
    unfold join at eq
    dsimp only at eq
    split at eq
    · contradiction
    next nz =>
      let j : Fin (k+1) := ⟨u.val-1,by omega⟩
      have val : j.val+1 = u.val := by unfold j;dsimp;omega
      rw [hm.last,hr.last,tip_last,tip_last] at eq
      cases mid : y.2.2 j with
      | some i =>
        rw [mid] at eq
        cases eq
        obtain ⟨sol,len⟩ := hm.read rfl (by simp;omega) j i mid
        constructor
        · simpa only [snoc] using sol.add v.getLast?.toList (by omega)
        · simp only [add,unpack_pack,List.length_take,List.length_append];omega
      | none =>
        rw [mid] at eq
        obtain ⟨i,left,rfl⟩ := Option.map_eq_some_iff.mp eq
        obtain ⟨sol,len⟩ := hl.read rfl (by simp;omega) j i left
        constructor
        · simpa only [← List.append_assoc,snoc] using sol.add
            (v.dropLast.getLast?.toList ++ v.getLast?.toList) (by rw [List.length_append];omega)
        · simp only [add,unpack_pack,List.length_take,List.length_append];omega

theorem good_reduce {f : R → Term (Option β ⊕ Empty)} {g : R → Summary k β X}
    {d : R → ℕ} (ok : ∀ j, Valid P (f j).close (d j) (g j))
    (u : Term (Option β ⊕ R)) : Valid P (u.fill f).close (cost d u) (reduce g u) := by
  induction u with
  | leaf x =>
    cases x with
    | inl a => exact good_literal _ _ a
    | inr j => exact ok j
  | node _ _ _ l m r => exact good_join l m r

end CellularAutomata.UniformLocal.Diagonal
