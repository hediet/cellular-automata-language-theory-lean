import CellularAutomata.proofs.advice_theory.chunks.collapse
import CellularAutomata.proofs.uniform_local.menu_geometry

/-!
# Finite future variation with linear slack

The same menu must work for continuations of *all* lengths. Its entries
are whole prefixes, not predictions to be truncated after seeing the suffix.
No effectiveness or consistency between different menus is assumed.
-/

namespace CellularAutomata

variable {α β Γ : Type} {A : Advice α β} {K L c d : ℕ}

def Advice.HasPrefixMenu (A : Advice α β) (K c : ℕ) : Prop :=
  ∀ p : Word α, ∃ menu : Finset (Word β), menu.card ≤ K ∧
    ∀ s : Word α, ∃ u ∈ menu, u <+: A (p ++ s) ∧ p.length - c*s.length ≤ u.length

/-- A single prediction covers all continuations with a nonblank
*whole* answer. This is stronger than bounding the menu size by two. -/
def Advice.HasLiveMenu (A : Advice α β) (b : β) (c : ℕ) :=
  ∀ p : Word α, ∃ u : Word β, ∀ s : Word α, A (p ++ s) ≠ List.replicate (p ++ s).length b →
    u <+: A (p ++ s) ∧ p.length - c*s.length ≤ u.length

namespace Advice.HasLiveMenu

variable {b : β}

theorem prefixMenu (h : A.HasLiveMenu b c) : A.HasPrefixMenu 2 c := by
  classical
  intro p
  obtain ⟨u,hit⟩ := h p
  refine ⟨{u,List.replicate p.length b},(Finset.card_insert_le ..).trans (by simp),fun s => ?_⟩
  by_cases blank : A (p ++ s) = List.replicate (p ++ s).length b
  · exact ⟨List.replicate p.length b,by simp,by simp [blank,List.prefix_replicate_iff],by simp⟩
  exact ⟨u,by simp,hit s blank⟩

theorem map (h : A.HasLiveMenu b c) (f : β → Γ) : (A.map f).HasLiveMenu (f b) c := by
  intro p
  obtain ⟨u,hit⟩ := h p
  refine ⟨u.map f,fun s live => ?_⟩
  obtain ⟨pre,len⟩ := hit s (fun e => live (by rw [Advice.map_apply,e,List.map_replicate]))
  exact ⟨pre.map f,by simpa using len⟩

theorem lift [Alphabet Γ] (h : A.HasLiveMenu b c) (π : Γ → α) :
    (A.lift π).HasLiveMenu b c := by
  intro p
  obtain ⟨u,hit⟩ := h (p.map π)
  refine ⟨u,fun s => ?_⟩
  simpa only [Advice.lift,List.map_append,List.length_append,List.length_map] using hit (s.map π)

end Advice.HasLiveMenu

/-- Slope `c` permits at most `c+1` letters per step. A guess need
not be length-preserving. -/
def Chunks.GuessAt [Alphabet α] (g : Word α → Word β) (c : ℕ) : Prop :=
  ∃ (X : Type) (_ : Alphabet X) (T : TwoStageAdvice α X) (f : X → Word β),
    (∀ x, (f x).length ≤ c+1) ∧ ∀ w, (T.advice w).flatMap f = g w

theorem Chunks.prefix_of_pieces {X : Type} {v : Word X} {f : X → Word β} {p s : Word α}
    (width : ∀ x, (f x).length ≤ c+1) (len : v.length = (p ++ s).length)
    (eq : v.flatMap f = A (p ++ s)) :
    (v.take p.length).flatMap f <+: A (p ++ s) ∧
      p.length - c*s.length ≤ ((v.take p.length).flatMap f).length := by
  have split : (v.take p.length).flatMap f ++ (v.drop p.length).flatMap f = A (p ++ s) := by
    rw [← List.flatMap_append,List.take_append_drop,eq]
  refine ⟨⟨_,split⟩,?_⟩
  have tail := flatMap_length_le f width (v.drop p.length)
  rw [List.length_drop,len,List.length_append,Nat.add_sub_cancel_left,Nat.succ_mul] at tail
  have size := congrArg List.length split
  rw [List.length_append,advice_len,List.length_append] at size
  omega

abbrev Advice.IsChunkedAt [Alphabet α] (A : Advice α β) (c : ℕ) : Prop :=
  Chunks.GuessAt A.f c

/-- The additive allowance in `depth` costs just one extra prediction
for the empty suffix. On nonempty suffixes doubling the slope suffices. -/
theorem UniformLocal.slopeMenu_iff_prefixMenu :
    SlopeMenu A ↔ ∃ K c, A.HasPrefixMenu K c := by
  classical
  constructor
  · rintro ⟨D,K,_,menus⟩
    refine ⟨K+1,2*D,fun p => ?_⟩
    obtain ⟨m,size,hit⟩ := menus p
    refine ⟨insert (A p) m,(Finset.card_insert_le ..).trans (Nat.succ_le_succ size),?_⟩
    intro s
    by_cases empty : s = []
    · exact ⟨A p,Finset.mem_insert_self ..,by simp [empty],by simp [empty]⟩
    obtain ⟨u,hu,len,pre⟩ := hit _ (List.prefix_append p s)
    refine ⟨u,Finset.mem_insert_of_mem hu,pre,?_⟩
    simp only [depth,List.length_append,Nat.add_sub_cancel_left,Nat.mul_add_one] at len
    have := Nat.le_mul_of_pos_right D (List.length_pos_of_ne_nil empty)
    rw [Nat.mul_assoc]
    omega
  · rintro ⟨K,c,menus⟩
    refine ⟨c+1,K,Nat.succ_pos _,fun p => ?_⟩
    obtain ⟨m,size,hit⟩ := menus p
    refine ⟨m,size,?_⟩
    rintro _ ⟨s,rfl⟩
    obtain ⟨u,hu,pre,len⟩ := hit s
    refine ⟨u,hu,?_,pre⟩
    simp only [depth,List.length_append,Nat.add_sub_cancel_left]
    exact le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul (Nat.le_succ c)
      (Nat.le_succ s.length)) p.length) len

namespace Advice

/-- The empty continuation forces the unique prediction to be `A p`. -/
theorem hasPrefixMenu_one_iff (c : ℕ) : A.HasPrefixMenu 1 c ↔ A.causal := by
  constructor
  · intro h w
    refine ⟨advice_len ..,fun i => ?_⟩
    obtain ⟨m,size,hit⟩ := h (w.take i)
    obtain ⟨u,hu,pre,len⟩ := hit []
    rw [List.append_nil] at pre
    have eq := pre.eq_of_length (le_antisymm pre.length_le (by simpa using len))
    obtain ⟨v,hv,right,_⟩ := hit (w.drop i)
    rw [List.take_append_drop,← Finset.card_le_one.mp size u hu v hv,eq] at right
    rwa [List.prefix_iff_eq_take,advice_len,List.length_take,← advice_len A w,
      ← List.take_take,List.take_length] at right
  · intro h p
    refine ⟨{A p},by simp,fun s => ⟨A p,by simp,?_,by simp⟩⟩
    rw [List.prefix_iff_eq_take,advice_len,← h.prefix, List.take_left]

theorem hasPrefixMenu_zero_iff_card :
    A.HasPrefixMenu K 0 ↔ ∀ p, (Set.univ.image (rel_repr A p)).encard ≤ K := by
  classical
  constructor
  · intro h p
    obtain ⟨m,size,hit⟩ := h p
    let n := m.image (List.take p.length)
    have card : n.card ≤ K := Finset.card_image_le.trans size
    refine (Set.encard_mono (b := (n : Set _)) ?_).trans ?_
    · rintro _ ⟨s,_,rfl⟩
      obtain ⟨u,hu,⟨t,eq⟩,len⟩ := hit s
      refine Finset.mem_image.mpr ⟨u,hu,?_⟩
      rw [rel_repr,← eq,List.take_append_of_le_length (by simpa using len)]
    · rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast card
  · intro bound p
    have finite := Set.finite_of_encard_le_coe (bound p)
    refine ⟨finite.toFinset,?_,fun s => ⟨rel_repr A p s,
      finite.mem_toFinset.mpr ⟨s,Set.mem_univ _,rfl⟩,List.take_prefix ..,by simp [rel_repr]⟩⟩
    have size := bound p
    rw [← finite.coe_toFinset,Set.encard_coe_eq_coe_finsetCard] at size
    exact ENat.natCast_le_natCast.mp size

theorem hasPrefixMenu_zero_iff :
    (∃ K, A.HasPrefixMenu K 0) ↔ A.finite_future_variation :=
  exists_congr fun _ => hasPrefixMenu_zero_iff_card

namespace HasPrefixMenu

theorem slack (h : A.HasPrefixMenu K c) (le : c ≤ d) : A.HasPrefixMenu K d := by
  intro p
  obtain ⟨m,size,hit⟩ := h p
  refine ⟨m,size,fun s => ?_⟩
  obtain ⟨u,mem,pre,len⟩ := hit s
  exact ⟨u,mem,pre,(Nat.sub_le_sub_left (Nat.mul_le_mul_right s.length le) _).trans len⟩

theorem map (h : A.HasPrefixMenu K c) (f : β → Γ) : (A.map f).HasPrefixMenu K c := by
  classical
  intro p
  obtain ⟨m,size,hit⟩ := h p
  refine ⟨m.image (List.map f),Finset.card_image_le.trans size,fun s => ?_⟩
  obtain ⟨u,hu,pre,len⟩ := hit s
  exact ⟨_,Finset.mem_image_of_mem _ hu,pre.map f,by simpa using len⟩

theorem comp {B : Advice β Γ} (h : A.HasPrefixMenu K c) (g : B.HasPrefixMenu L d) :
    (A.compose B).HasPrefixMenu (K*L) (c+d*(c+1)) := by
  classical
  choose next sizes covers using g
  intro p
  obtain ⟨m,size,hit⟩ := h p
  refine ⟨m.biUnion next,(Finset.card_biUnion_le_card_mul m next L
    (fun u _ => sizes u)).trans (Nat.mul_le_mul_right L size),fun s => ?_⟩
  obtain ⟨u,hu,⟨t,eq⟩,left⟩ := hit s
  obtain ⟨v,hv,pre,right⟩ := covers u t
  refine ⟨v,Finset.mem_biUnion.mpr ⟨u,hu,hv⟩,by rwa [eq] at pre,?_⟩
  have len := congrArg List.length eq
  rw [List.length_append,advice_len,List.length_append] at len
  have := Nat.mul_le_mul_left d (show t.length ≤ (c+1)*s.length by rw [Nat.succ_mul];omega)
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem lift [Alphabet Γ] (h : A.HasPrefixMenu K c) (π : Γ → α) :
    (A.lift π).HasPrefixMenu K c := by
  intro p
  obtain ⟨m,size,hit⟩ := h (p.map π)
  refine ⟨m,size,fun s => ?_⟩
  simpa only [Advice.lift,List.map_append,List.length_map] using hit (s.map π)

theorem zip {B : Advice α Γ} (h : A.HasPrefixMenu K c) (g : B.HasPrefixMenu L d) :
    (A.zip B).HasPrefixMenu (K*L) (max c d) := by
  classical
  intro p
  obtain ⟨m,size,hit⟩ := h p
  obtain ⟨n,count,get⟩ := g p
  refine ⟨(m ×ˢ n).image (fun z => z.1 ⨂ z.2),Finset.card_image_le.trans
    (by rw [Finset.card_product];exact Nat.mul_le_mul size count),fun s => ?_⟩
  obtain ⟨u,hu,⟨t,eq⟩,left⟩ := hit s
  obtain ⟨v,hv,⟨r,eq'⟩,right⟩ := get s
  refine ⟨u ⨂ v,Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩,?_,?_⟩
  · rw [zip_apply,← eq,← eq',List.prefix_iff_eq_take,List.length_zip]
    conv_rhs =>
      rw [List.zip_eq_zipWith,List.take_zipWith,List.take_append_of_le_length (min_le_left ..),
        List.take_append_of_le_length (min_le_right ..)]
    simpa only [List.length_zipWith,List.zip_eq_zipWith,List.take_zipWith] using
      (List.take_length (l := u ⨂ v)).symm
  · rw [List.length_zip]
    exact le_min ((Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (le_max_left ..)) _).trans left)
      ((Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (le_max_right ..)) _).trans right)

end HasPrefixMenu

variable [Alphabet α] [Alphabet β]

theorem IsChunkedAt.chunked (h : A.IsChunkedAt c) : A.IsChunked := by
  obtain ⟨X,inst,T,f,_,run⟩ := h
  exact ⟨X,inst,T,f,run⟩

theorem isChunked_iff_exists_chunkedAt : A.IsChunked ↔ ∃ c, A.IsChunkedAt c := by
  constructor
  · rintro ⟨X,inst,T,f,run⟩
    let c := Finset.univ.sup fun x => (f x).length
    exact ⟨c,X,inst,T,f,fun x => (Finset.le_sup (f := fun a => (f a).length)
      (Finset.mem_univ x)).trans (Nat.le_succ c),run⟩
  · exact fun ⟨_,h⟩ => h.chunked

theorem map_eq_of_unit_chunks {f : Γ → Word β} (width : ∀ x, (f x).length ≤ 1)
    (v : Word Γ) (len : (v.flatMap f).length = v.length) :
    v.map (fun x => (f x).headD default) = v.flatMap f := by
  have bound (w : Word Γ) : (w.flatMap f).length ≤ w.length := by
    induction w with
    | nil => exact le_rfl
    | cons x w ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := width x
      omega
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons] at len
    have := width x
    have := bound v
    obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp (show (f x).length = 1 by omega)
    rw [List.map_cons,List.flatMap_cons,ih (by omega)]
    simp [eq]

/-- With at most one output per step, length preservation forces every
chunk that occurs to be a singleton. -/
theorem isChunkedAt_zero_iff : A.IsChunkedAt 0 ↔ Nonempty A.IsTwoStageAdvice := by
  constructor
  · rintro ⟨X,inst,T,f,width,run⟩
    let out := fun x => (f x).headD default
    have eq : T.advice.map out = A := by
      apply advice_eq_iff
      funext w
      rw [map_apply,map_eq_of_unit_chunks width _ (by rw [run];simp),run]
    rw [← eq]
    exact (hasPacketStages_zero_iff _).mp ((HasPacketStages.twoStage ⟨T,rfl⟩).map out)
  · rintro ⟨⟨T,rfl⟩⟩
    exact ⟨_,_,T,fun x => [x],fun _ => le_rfl,fun _ => List.flatMap_singleton' _⟩

/-- One prediction per backward state. Only the suffix chunks are
missing, so a maximum chunk length of `c+1` costs slope `c`. -/
theorem hasPrefixMenu_of_chunks [Alphabet Γ] (T : TwoStageAdvice α Γ) (f : Γ → Word β)
    (run : ∀ w, (T.advice w).flatMap f = A w) (width : ∀ x, (f x).length ≤ c+1) :
    A.HasPrefixMenu (Fintype.card T.M.Q) c := by
  intro p
  refine ⟨(possible_advice_prefixes T p).image (List.flatMap f),
    Finset.card_image_le.trans (two_stage_restriction_cardinality T p),fun s => ?_⟩
  exact ⟨_,Finset.mem_image.mpr ⟨_,two_stage_advice_in_possible T p s,rfl⟩,
    Chunks.prefix_of_pieces width (advice_len ..) (run _)⟩

theorem IsChunkedAt.prefixMenu (h : A.IsChunkedAt c) : ∃ K, A.HasPrefixMenu K c := by
  obtain ⟨X,inst,T,f,width,run⟩ := h
  exact ⟨_,hasPrefixMenu_of_chunks T f run width⟩

theorem IsChunked.uniform (h : A.IsChunked) : A.IsUniformlyLocallySimulatable :=
  h.prepared.one.simulatable

theorem IsUniformlyLocallySimulatable.closed_and_menu (h : A.IsUniformlyLocallySimulatable) :
    Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c :=
  ⟨⟨h.toRtClosed⟩, UniformLocal.slopeMenu_iff_prefixMenu.mp (.of_uniform h)⟩

theorem IsChunked.closed_and_menu (h : A.IsChunked) :
    Nonempty A.rt_closed ∧ ∃ K c, A.HasPrefixMenu K c :=
  h.uniform.closed_and_menu

end Advice

end CellularAutomata
