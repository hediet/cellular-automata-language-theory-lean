import CellularAutomata.proofs.uniform_local.pace.guards
import CellularAutomata.proofs.uniform_local.pace.window

/-!
# Timed readings on a single bit lift

An exact reading made before the mark predicts the entire retained bit
track through the requested length. In particular it is a prediction
by the *unmarked* bank. Guarding that bank suffices for every possible
mark, continuation and consumer, without multiplying the error by the
number of queries.

On the original alphabet we can instead count exceptional *inputs*.
This works on any binary subtree, even when the two available letters
depend on all previous choices. The list machine uses neither these
choices nor the description of the subtree.
-/

namespace CellularAutomata.UniformLocal.Pace

open CellAutomaton Votes

variable {α β I Y : Type} {A : Advice α β} {c q k : ℕ}

namespace Guards

variable (F : I → Reader α β)

def forecast (v : Word (α × Bool)) (i : I) :=
  ((endpoint (F i) (mark v 0)).payload.map Prod.fst).map first

variable [Alphabet α] {F}

theorem arrival {v : Word (α × Bool)} {slack : ℕ → ℕ}
    (safe : Safe (forecast F) v slack) {s : Word (Tagged α)} {t r : ℕ} {i : I}
    (before : k = 0 ∨ t < k) (inside : t ≤ v.length) (paid : r ≤ v.length)
    (hit : endpoint (F i) ((mark v k).take t) =
      root (((A.lift underlying).retainInput (mark v k ++ s)).take r)) :
    r ≤ t + slack r := by
  have same : (mark v k).take t = mark (v.take t) 0 := by
    rw [mark,mark,List.zip_eq_zipWith,List.take_zipWith,marker_list_take inside,
      marker_list_of_out_of_range t k before,List.length_take_of_le inside]
    rfl
  rw [same] at hit
  let u := ((A.lift underlying).retainInput (mark v k ++ s)).take r
  have len : u.length = r := List.length_take_of_le (by simp;omega)
  have raw : u.map Prod.fst = (mark v k).take r := by
    rw [List.map_take,Advice.retainInput_fst,List.take_append_of_le_length (by simpa)]
  apply safe r paid t i
  change endpoint _ _ = root u at hit
  rw [forecast,hit,root,tip_payload _ _ (by omega),raw]
  simp only [show @first α = Prod.snd ∘ Prod.fst from rfl,← List.map_map,List.map_take,Votes.raw]
  exact List.prefix_rfl

variable [Alphabet β] [Alphabet I] [Alphabet Y]

private def bank (F : I → Reader α β) (D : CArtTransducer (α × β) Y) :=
  ProdCA fun i => (F i).compile (marked D underlying Prod.snd)

private theorem mass_after (read : Archives (A.lift underlying) 2 c F)
    (D : CArtTransducer (α × β) Y) (v : Word (α × Bool)) (s : Word α)
    (safe : Safe (forecast F) v (fun r => q+(v.length-r)))
    (pos : 0 < k) (room : k + 4*(q+c*s.length) ≤ v.length) :
    v.length-(k-1) ≤ 4*(window (k-1) v.length ((bank F D).trace (mark v k))
      (D.trace (A.retainInput (v.map Prod.fst ++ s)) (k-1))).card := by
  let u := tagged s 0 0
  let lengths := Finset.Icc ((v.length+k+q+1)/2) (v.length-c*s.length)
  obtain ⟨sites,many,valid⟩ := read.slots (mark v k) u
    (List.ne_nil_of_length_pos (by simp;omega)) lengths (fun r hr => by
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hr
      simp [u];omega)
  apply le_trans (b := 4*lengths.card) (by rw [Nat.card_Icc];omega)
  apply Nat.mul_le_mul_left _ (many.trans _)
  apply Finset.card_le_card
  intro z hz
  obtain ⟨lt,r,hr,hit⟩ := valid z hz
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hr
  have tick : z.1 < v.length := by simpa using lt
  have late : k-1 ≤ z.1 := by
    by_contra! early
    have := arrival safe (.inr (by omega)) tick (by omega) hit
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨late,tick⟩,Finset.mem_univ _⟩,?_⟩
  have vote := answer F (marked D underlying Prod.snd) lt (by omega : 0 < r)
    (by simp [u];omega) hit
  rw [marked_at A _ _ _ _ pos (by omega) (by simp [u];omega)] at vote
  · have erase : (mark v k).map underlying = v.map Prod.fst := by
      rw [show @underlying α = Prod.fst ∘ Prod.fst from rfl,← List.map_map,Votes.raw]
    simpa only [bank,u,List.map_append,erase,tagged_raw] using vote
  rw [List.map_append,bits,List.take_append_of_le_length (by rw [marker_list_len];omega),
    marker_list_take (by omega)]

end Guards

namespace Votes

variable [Alphabet α] [Alphabet I] (F : I → Reader α β)

private theorem recent (p : Word α) {j a : ℕ} (le : j ≤ p.length)
    (safe : ∀ t i, prediction F (p.take t) i = p.take j → j ≤ t+a) :
    charge F (p.take j) ≤ (a+1)*Fintype.card I := by
  have sub : claims F (p.take j) ⊆ Finset.Ico (j-(a+1)) j ×ˢ Finset.univ := by
    intro z hz
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hz
    have lt := Finset.mem_range.mp (Finset.mem_product.mp mem).1
    rw [List.length_take_of_le le] at lt
    rw [List.take_take,min_eq_left (show z.1+1 ≤ j from lt)] at hit
    have := safe _ _ hit
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,lt⟩,Finset.mem_univ _⟩
  apply (Finset.card_le_card sub).trans
  rw [Finset.card_product,Nat.card_Ico,Finset.card_univ]
  exact Nat.mul_le_mul_right _ (by omega)

theorem rare_charge (B : Advice Bool α) (causal : B.causal) (inj : Function.Injective B.f)
    (r d n : ℕ) :
    ∃ E : Finset (Word Bool), E.card * 2^(r*d) ≤ 2*Fintype.card I * 2^n ∧
      ∀ x, x.length = n → x ∉ E → ∀ j < n, d ≤ n-j →
        charge F ((B x).take j) ≤ (r+2)*Fintype.card I*(n-j) := by
  let f := fun (v : Word (Unit × Bool)) i =>
    Function.invFun B.f (prediction F (B (v.map Prod.snd)) i)
  let u := List.replicate n ()
  obtain ⟨E,size,safe⟩ := Guards.random f u (r*d)
  refine ⟨E,by simpa only [u,List.length_replicate] using size,fun x len clean j lt gap => ?_⟩
  have eq : x.length = u.length := len.trans (List.length_replicate ..).symm
  have known := safe x eq clean j (by simp [u,len];omega)
  have bound : r*d+(u.length-j)+1 ≤ (r+2)*(n-j) := by
    have := Nat.mul_le_mul_left r gap
    rw [Nat.add_mul,show u.length = n from List.length_replicate ..]
    omega
  rw [mul_right_comm]
  apply le_trans _ (Nat.mul_le_mul_right _ bound)
  apply recent F _ (by simp [len];omega)
  intro t i hit
  apply known t i
  simp only [f,List.map_take,List.map_snd_zip eq.le,(causal x).2]
  rw [hit,← (causal x).2 j,Function.leftInverse_invFun inj]

end Votes

def GuardedLists (A : Advice α β) (C K : ℕ) (good : Word (α × Bool) → Prop) :=
  ∀ (Y : Type) [Alphabet Y] (D : CArtTransducer (α × β) Y),
    ∃ M : CArtTransducer (Tagged α) (Finset Y), ∀ (v : Word (α × Bool)) (k : ℕ),
      0 < k → k ≤ v.length →
      let answers := M.trace (mark v k) (v.length-1)
      answers.card ≤ K ∧ (good v → ∀ s : Word α, k+C*s.length ≤ v.length →
        D.trace (A.retainInput (v.map Prod.fst ++ s)) (k-1) ∈ answers)

variable [Alphabet α] [Alphabet β]

/-- No guard track. For any precision `r`, one machine per observer
works at *every* distance scale `d`. At most a fraction `K/2^(r*d)`
of inputs on each binary subtree can miss any affordable observation
at least `d` ticks from the end, counting the marked tick itself. -/
theorem typical_lists (h : A.IsUniformlyLocallySimulatable) :
    ∃ C > 0, ∃ K : ℕ, ∀ r : ℕ, ∃ good : Word α → ℕ → Prop,
      (∀ B : Advice Bool α, B.causal → Function.Injective B.f → ∀ d n : ℕ,
        ∃ E : Finset (Word Bool), E.card * 2^(r*d) ≤ K * 2^n ∧
          ∀ x, x.length = n → x ∉ E → ∀ j < n, d ≤ n-j → good (B x) j) ∧
      ∀ (Y : Type) [Alphabet Y] (D : CArtTransducer (α × β) Y),
        ∃ M : CArtTransducer (α × Bool) (Finset Y), ∀ (p : Word α) (k : ℕ),
          0 < k → k ≤ p.length →
          let answers := M.trace (mark p k) (p.length-1)
          answers.card ≤ K ∧ ∀ s : Word α, k+C*s.length ≤ p.length →
            (s.length ≤ r ∨ good p (k-1)) →
              D.trace (A.retainInput (p ++ s)) (k-1) ∈ answers := by
  obtain ⟨C,pos,K,I,_,F,bound,lists⟩ := charged_lists h
  refine ⟨C,pos,K,fun r => ?_⟩
  let q := (r+2)*Fintype.card I
  have large : r+2 ≤ q := Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine ⟨fun p j => charge F (p.take j) ≤ q*(p.length-j),fun B causal inj d n => ?_,
    fun Y _ D => ?_⟩
  · obtain ⟨E,size,ok⟩ := rare_charge F B causal inj r d n
    refine ⟨E,size.trans (Nat.mul_le_mul_right _ bound),fun x len clean j lt gap => ?_⟩
    simpa only [advice_len,len] using ok x len clean j lt gap
  obtain ⟨M,run⟩ := lists q (by omega) Y D
  refine ⟨M,fun p k pos le => ⟨(run p k pos le).1,fun s room ok => ?_⟩⟩
  exact (run p k pos le).2 s room (ok.imp_left (by omega))

open Guards in
/-- One causal colouring works for all precision parameters. Alternatively,
independent bits give a simultaneous error bound on all the cuts of the
given word. The list-size bound holds even on the exceptional colourings. -/
theorem guarded_lists (h : A.IsUniformlyLocallySimulatable) :
    ∃ C > 0, ∃ (K : ℕ) (G : Advice α (α × Bool)), G.causal ∧
      (∀ p, (G p).map Prod.fst = p) ∧ ∀ q ≥ K, ∃ good : Word (α × Bool) → Prop,
        (∀ p, good (G p)) ∧
        (∀ p : Word α, ∃ E : Finset (Word Bool), E.card * 2^q ≤ K * 2^p.length ∧
          ∀ x, x.length = p.length → x ∉ E → good (p ⨂ x)) ∧
        GuardedLists A C K good := by
  have lifted : (A.lift underlying).IsUniformlyLocallySimulatable :=
    (letterwise_simulatable underlying).comp h
  obtain ⟨c,_,I,_,F,read⟩ := archive lifted 2
  obtain ⟨B,d,menu⟩ := h.closed_and_menu.2
  obtain ⟨G,causal,erase,guard⟩ := causal (forecast F)
  let K := B+8*Fintype.card I
  let C := d+4*(c+1)
  refine ⟨C,by unfold C;omega,K,G,causal,erase,fun q hq =>
    ⟨fun v => Safe (forecast F) v (fun r => q+(v.length-r)),?_,?_,?_⟩⟩
  · intro p j le t i hit
    have := guard p j le t i hit
    dsimp only at this ⊢
    unfold K at hq
    omega
  · intro p
    obtain ⟨E,size,ok⟩ := random (forecast F) p q
    refine ⟨E,size.trans (Nat.mul_le_mul_right _ (by unfold K;omega)),fun x len out => ?_⟩
    simpa only [List.length_zip,len,min_self] using ok x len out
  intro Y _ D
  obtain ⟨S,small⟩ := short_lists h.toRtClosed menu q Y D
  let dropBit := fun x : Tagged α => (x.1.1,x.2)
  obtain ⟨V,votes⟩ := gated 1 4 (by decide) (gate (α × Bool)) (Guards.bank F D)
  refine ⟨(S.map_embed (Option.map dropBit) ⨂ V).map_project fun z => z.1 ∪ z.2,
    fun v k pos le => ?_⟩
  have same : (mark v k).map dropBit = mark (v.map Prod.fst) k := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [mark,dropBit]
  have big := votes (mark v k) (k-1) (by simp;omega) (fun t _ => gate_at v pos le t)
  rw [length_mark,one_mul] at big
  have top := small (v.map Prod.fst) k pos (by simpa)
  rw [List.length_map] at top
  simp only [trace_of_map_project,Function.comp_apply,ca_zip_trac,map_embed_trace,same]
  refine ⟨(Finset.card_union_le ..).trans ?_,fun safe s room => ?_⟩
  · have := top.1
    have := big.1
    unfold K
    omega
  simp only [C,add_mul,mul_assoc,Nat.succ_mul] at room
  by_cases short : s.length ≤ q
  · exact Finset.mem_union_left _ ((top.2 _).mpr ⟨s,short,by omega,rfl⟩)
  apply Finset.mem_union_right
  apply (big.2 _).mpr
  exact mass_after read D v s safe pos (by omega)

end CellularAutomata.UniformLocal.Pace
