import CellularAutomata.proofs.advice_theory.chunks.inverse
import CellularAutomata.proofs.advice_theory.chunks.observable
import CellularAutomata.proofs.advice_theory.chunks.packed_copy

/-!
# A width-three test for the plain menu converse

Write `q = r+4`. Give each input letter `q` cells, then append a checked
copy of the input and answer followed by filler, `q-1` cells per letter
in total. A fixed substitution of width three can wait for the copy.
At width two, *all* nonblank output must already be predicted at the
end of the header: the suffix can pay only for the trailing blanks.

The guard is the only language test. Neither the substitution nor the
alphabet depends on the slope of the original menu.
-/

namespace CellularAutomata.Chunks.Retiming

open MenuTests PackedCopy

variable {α β X Y : Type} {A : Advice α β} {K r : ℕ}

abbrev Token (α β : Type) := Option α ⊕ ((α × β) ⊕ Bool)

instance : Inhabited (Token α β) := ⟨.inr (.inr false)⟩

def emit : Token α β → Word (Option β)
  | .inl _ => []
  | .inr (.inl x) => [some x.2]
  | .inr (.inr b) => if b then [none,none,none] else [none,none]

private def block (r : ℕ) (a : α) := some a :: List.replicate (r+3) none

private def filler (r : ℕ) (_ : α × β) := true :: true :: List.replicate r false

def front (r : ℕ) (p : Word α) : Word (Token α β) :=
  (p.flatMap (block r)).map Sum.inl

def tail (r : ℕ) (z : Word (α × β)) : Word (Token α β) :=
  (z.map Sum.inl ++ (z.flatMap (filler r)).map Sum.inr).map Sum.inr

def code (r : ℕ) (z : Word (α × β)) := front r (z.map Prod.fst) ++ tail r z

def guard (r : ℕ) (A : Advice α β) : Language (Token α β) :=
  {v | ∃ z ∈ A.graph_language, v = code r z}

private def right : X ⊕ Y → Word Y := Sum.elim (fun _ => []) (fun x => [x])

private theorem right_eq (p : Word X) (s : Word Y) :
    (p.map Sum.inl ++ s.map Sum.inr).flatMap right = s := by
  simp [right,List.flatMap_map]

theorem guard_rt [Alphabet α] [Alphabet β]
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) (r : ℕ) :
    guard r A ∈ ℒ (CA_rt (Token α β)) := by
  let copy := fun v : Word (Token α β) => (v.flatMap right).flatMap leftLetters
  have first : Test fun v => v.flatMap leftLetters = ((copy v).map Prod.fst).flatMap (block r) := by
    simp only [copy,List.flatMap_map,List.flatMap_assoc]
    exact Test.equal _ _
  have last : Test fun v => (v.flatMap right).flatMap right = (copy v).flatMap (filler r) := by
    simp only [copy,List.flatMap_assoc]
    exact Test.equal _ _
  have check : Test fun v => copy v ∈ A.graph_language :=
    ((Test.iff_rt.mpr graph).flatMap leftLetters).flatMap right
  refine Test.iff_rt.mp ((ordered.conj ((ordered.flatMap right).conj
    (first.conj (last.conj check)))).congr fun v => ?_)
  constructor
  · rintro ⟨⟨p,s,rfl⟩,ok,hp,hs,hz⟩
    rw [right_eq] at ok
    obtain ⟨z,t,rfl⟩ := ok
    simp only [copy,left_eq,right_eq] at hp hs hz
    exact ⟨z,hz,by rw [hp,hs];rfl⟩
  rintro ⟨z,hz,rfl⟩
  simp only [code,front,tail,copy,left_eq,right_eq]
  exact ⟨⟨_,_,rfl⟩,⟨_,_,rfl⟩,trivial,trivial,hz⟩

@[simp] theorem front_length (r : ℕ) (p : Word α) :
    (front (β := β) r p).length = (r+4)*p.length := by
  simp [front,List.length_flatMap,block,List.map_const',Nat.mul_comm]

@[simp] theorem tail_length (r : ℕ) (z : Word (α × β)) :
    (tail r z).length = (r+3)*z.length := by
  simp [tail,List.length_flatMap,filler,List.map_const',Nat.mul_comm]
  ring

@[simp] theorem code_length (r : ℕ) (z : Word (α × β)) :
    (code r z).length = (2*r+7)*z.length := by
  simp only [code,List.length_append,front_length,tail_length,List.length_map]
  ring

private theorem blanks (r : ℕ) (z : Word (α × β)) :
    (z.flatMap (filler r)).flatMap
      (fun b => emit (α := α) (β := β) (.inr (.inr b))) =
    List.replicate (2*(r+3)*z.length) none := by
  let f := fun b => emit (α := α) (β := β) (.inr (.inr b))
  have short (k) : (List.replicate k false).flatMap f = List.replicate (2*k) none := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,List.flatMap_cons,ih,Nat.mul_succ,add_comm,List.replicate_add]
      rfl
  induction z with
  | nil => simp
  | cons x z ih =>
    rw [List.flatMap_cons,List.flatMap_append,ih,List.length_cons,Nat.mul_succ _ z.length,
      add_comm _ (2*(r+3)),List.replicate_add]
    congr 1
    change (true :: true :: List.replicate r false).flatMap f = _
    rw [List.flatMap_cons,List.flatMap_cons,short,show 2*(r+3) = 6+2*r by omega,
      List.replicate_add]
    rfl

theorem code_emit (r : ℕ) (z : Word (α × β)) :
    (code r z).flatMap emit =
      (z.map Prod.snd).map some ++ List.replicate (2*(r+3)*z.length) none := by
  simp only [code,front,tail,List.flatMap_append,List.flatMap_map,List.map_append]
  rw [blanks]
  have skip (v : Word (Option α)) : v.flatMap (fun _ => ([] : Word (Option β))) = [] := by
    simp
  rw [List.map_map]
  simp only [emit,skip,List.nil_append,Function.comp_def,List.map_eq_flatMap]

open Classical in
noncomputable def advice (r : ℕ) (A : Advice α β) : Advice (Token α β) (Option β) where
  f v := if v ∈ guard r A then v.flatMap emit else List.replicate v.length none
  len v := by
    split
    · next h =>
      obtain ⟨z,_,rfl⟩ := h
      simp only [code_emit,List.length_append,List.length_map,List.length_replicate,code_length]
      ring
    simp

theorem on_code {z : Word (α × β)} (hz : z ∈ A.graph_language) (r : ℕ) :
    advice r A (code r z) =
      (A (z.map Prod.fst)).map some ++ List.replicate (2*(r+3)*z.length) none := by
  have ok : code r z ∈ guard r A := ⟨z,hz,rfl⟩
  change z.map Prod.snd = _ at hz
  simp only [advice,ite_eq_left ok,code_emit,hz]

theorem wide [Alphabet α] [Alphabet β]
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) (r : ℕ) :
    (advice r A).IsChunkedAt 2 := by
  have raw (f : Token α β → Word (Option β)) (size : ∀ x, (f x).length ≤ 3) :
      GuessAt (fun w => w.flatMap f) 2 :=
    ⟨_,_,ca_to_two_stage (ca_trace_id_word _),f,size,fun w => by
      rw [ca_to_two_stage_spec,ca_trace_id_scan_temporal];rfl⟩
  have yes := raw emit (by rintro (_|(_|(_|_))) <;> simp [emit])
  have no : GuessAt (fun w : Word (Token α β) => List.replicate w.length (none : Option β)) 2 := by
    simpa only [← List.map_eq_flatMap,List.map_const'] using raw (fun _ => [none]) (by simp)
  exact yes.branch no (guard_rt graph r)

theorem front_append (r : ℕ) (p s : Word α) :
    front (β := β) r (p ++ s) = front r p ++ front r s := by
  rw [front,List.flatMap_append,List.map_append]
  rfl

def read (v : Word (Token α β)) := erase (v.flatMap leftLetters)

theorem read_append (v w : Word (Token α β)) :
    read (v ++ w) = read v ++ read w := by
  simp only [read,erase,List.flatMap_append]

theorem read_front (r : ℕ) (p : Word α) : read (β := β) (front r p) = p := by
  have first : (front (β := β) r p).flatMap leftLetters = p.flatMap (block r) := by
    simpa only [front,List.map_nil,List.append_nil] using
      left_eq (p.flatMap (block r)) ([] : Word ((α × β) ⊕ Bool))
  have one (a : α) : erase (block r a) = [a] := erase_padded [a] (r+3)
  rw [read,first,erase,List.flatMap_assoc]
  exact (List.flatMap_congr (fun a _ => one a)).trans (List.flatMap_singleton' p)

theorem front_singleton (r : ℕ) (a : α) :
    front (β := β) r [a] = .inl (some a) :: List.replicate (r+3) (.inl none) := by
  simp [front,block]

private theorem input {p s : Word (Token α β)} {z : Word (α × β)}
    (e : p ++ s = code r z) : read p <+: z.map Prod.fst ∧
    ((r+4)*(read p).length < p.length → read p = z.map Prod.fst) := by
  have pre : read p <+: z.map Prod.fst := by
    refine ⟨read s,?_⟩
    rw [← read_append,e,code,read_append,read_front]
    have skip : read (tail r z) = [] := by
      have h := left_eq ([] : Word (Option α)) (z.map Sum.inl ++ (z.flatMap (filler r)).map Sum.inr)
      simp only [List.map_nil,List.nil_append] at h
      rw [read,tail,h];rfl
    rw [skip,List.append_nil]
  refine ⟨pre,fun late => ?_⟩
  obtain ⟨_|⟨a,t⟩,eq⟩ := pre
  · simpa using eq
  let next := front (β := β) r (read p) ++ [.inl (some a)]
  have sub : next <+: p ++ s := by
    rw [e,code,← eq,front_append]
    refine (List.prefix_append_right_inj _ |>.mpr ?_).trans (List.prefix_append ..)
    exact ⟨(List.replicate (r+3) (none : Option α) ++ t.flatMap (block r)).map Sum.inl,rfl⟩
  have inside := List.prefix_of_prefix_length_le sub (List.prefix_append p s)
    (by simp only [next,List.length_append,front_length,List.length_singleton];omega)
  have seen : read next <+: read p := (inside.flatMap leftLetters).flatMap Option.toList
  rw [read_append,read_front] at seen
  have impossible := seen.length_le
  change (read p ++ [a]).length ≤ _ at impossible
  simp at impossible

/-- The added prediction is the blank branch. Mid-block prefixes count
the letter at the *start* of the block, so no rounding slack is needed. -/
theorem menu (h : A.HasPrefixMenu K (2*r+7)) :
    (advice r A).HasPrefixMenu (K+1) 1 := by
  classical
  intro p
  let w := read p
  let predict := fun u : Word β =>
    if p.length ≤ (r+4)*w.length then u.map some
    else (A w).map some ++ List.replicate (2*(r+3)*w.length) none
  obtain ⟨m,count,hit⟩ := h w
  refine ⟨insert (List.replicate p.length none) (m.image predict),
    (Finset.card_insert_le ..).trans (Nat.succ_le_succ (Finset.card_image_le.trans count)),
    fun s => ?_⟩
  by_cases ok : p ++ s ∈ guard r A
  · obtain ⟨z,hz,e⟩ := ok
    obtain ⟨pre,late⟩ := input e
    obtain ⟨t,eq⟩ := pre
    obtain ⟨u,mem,sub,long⟩ := hit t
    have n : z.length = w.length + t.length := by
      rw [← List.length_map (f := Prod.fst),← eq,List.length_append]
    have size : p.length + s.length = (2*r+7)*z.length := by
      rw [← List.length_append,e,code_length]
    refine ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem predict mem),?_⟩
    rw [e,on_code hz]
    dsimp only [predict]
    by_cases early : p.length ≤ (r+4)*w.length
    · rw [ite_eq_left early,← eq,List.length_map]
      refine ⟨(sub.map some).trans (List.prefix_append ..),?_⟩
      rw [n,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at size
      rw [Nat.add_mul] at early
      omega
    have same : w = z.map Prod.fst := late (lt_of_not_ge early)
    rw [ite_eq_right early,same,List.length_map,← on_code hz,← e]
    exact ⟨List.prefix_rfl,by rw [advice_len,List.length_append];omega⟩
  exact ⟨_,Finset.mem_insert_self ..,by simp [advice,ok,List.prefix_replicate_iff],by simp⟩

theorem recover (p s : Word α) :
    ∃ v : Word (Token α β), (front (β := β) r p).length - v.length =
      p.length - (2*r+7)*s.length ∧
      ∀ u, u <+: advice r A (front r p ++ v) →
        erase u = (A (p ++ s)).take u.length := by
  let w := p ++ s
  obtain ⟨z,hz,eq⟩ : ∃ z ∈ A.graph_language, z.map Prod.fst = w :=
    ⟨w ⨂ A w,(A.zip_mem_graph_language_iff w _ (A.len w)).mpr rfl,
      List.map_fst_zip (A.len w).ge⟩
  have n : z.length = p.length + s.length := by
    rw [← List.length_map (f := Prod.fst),eq,List.length_append]
  refine ⟨front r s ++ tail r z,?_,fun u pre => ?_⟩
  · rw [List.length_append,front_length,front_length,tail_length,n,Nat.mul_add]
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  rw [← List.append_assoc,← front_append,show p ++ s = z.map Prod.fst from eq.symm,
    ← code,on_code hz,eq] at pre
  conv_lhs =>
    rw [List.prefix_iff_eq_take.mp pre,List.take_append,← List.map_take,List.take_replicate,
      erase_padded]

theorem menu_of_retimed (h : (advice r A).HasPrefixMenu K 1) :
    A.HasPrefixMenu K (2*r+7) := by
  classical
  intro p
  obtain ⟨m,count,hit⟩ := h (front r p)
  refine ⟨m.image erase,Finset.card_image_le.trans count,fun s => ?_⟩
  obtain ⟨v,size,read⟩ := recover (r := r) (A := A) p s
  obtain ⟨x,hx,pre,long⟩ := hit v
  rw [one_mul,size] at long
  refine ⟨_,Finset.mem_image_of_mem erase hx,?_⟩
  rw [read x pre,List.length_take,advice_len,List.length_append]
  exact ⟨List.take_prefix ..,by omega⟩

end CellularAutomata.Chunks.Retiming
