import CellularAutomata.proofs.advice_theory.fuel.writes

/-!
# One universal revisable tape

The header `0^pair(e,x) 1` selects program `e` and row `x`. All the
remaining cells are output columns, not a second input to the program.
Iteration `pair(i,s)` revisits column `i` and runs bounded evaluations
of its first `s+1` approximations. Use the largest index that finishes,
not necessarily `s`: a total program may always take longer than `s`
to compute approximation `s`.
-/

namespace CellularAutomata.Fuel

open Fractional MarkedPrefix Nat.Partrec Denumerable Encodable

def LimitComputable (g : ℕ → ℕ → Bool) : Prop :=
  ∃ h : ℕ × ℕ × ℕ → Bool, Computable h ∧ ∀ x i, ∃ N, ∀ t ≥ N, h (x,i,t) = g x i

/-- The guarantee is per convergent column. No global convergence, modulus
of convergence or successful evaluation by a particular deadline is assumed.
Positive program numbers leave inputs starting with one free for batching. -/
def IsUniversalTape (A : Advice Bool Bool) : Prop :=
  ∀ h : ℕ × ℕ × ℕ → Bool, Computable h → ∃ e > 0, ∀ x i b,
    (∃ N, ∀ t ≥ N, h (x,i,t) = b) → Settles A (Nat.pair e x) i b

namespace Tape

private def probe (z : ℕ × ℕ) (j : ℕ) : Option ℕ :=
  Code.evaln z.2.unpair.2 (ofNat Code z.1.unpair.1)
    (Nat.pair z.1.unpair.2 (Nat.pair z.2.unpair.1 j))

private def best (z : ℕ × ℕ) :=
  Nat.findGreatest (fun j => (probe z j).isSome = true) z.2.unpair.2

private def command (r k : ℕ) : ℕ × Bool :=
  (k.unpair.1,(probe (r,k) (best (r,k))).getD 0 == 1)

private theorem primitive : Primrec₂ command := by
  have row : Primrec fun z : ℕ × ℕ => z.1.unpair := Primrec.unpair.comp .fst
  have tick : Primrec fun z : ℕ × ℕ => z.2.unpair := Primrec.unpair.comp .snd
  have bound := Primrec.snd.comp tick
  have col := Primrec.fst.comp tick
  have code := (Primrec.ofNat Code).comp (Primrec.fst.comp row)
  have arg := Primrec.snd.comp row
  have test : Primrec₂ probe :=
    Code.primrec_evaln.comp (((bound.pair code).comp .fst).pair
      (Primrec₂.natPair.comp (arg.comp .fst) (Primrec₂.natPair.comp (col.comp .fst) .snd)))
  have choose : Primrec best := Primrec.nat_findGreatest bound
    (Primrec.eq.comp (Primrec.option_isSome.comp (test.comp .fst .snd)) (.const true))
  exact col.pair (Primrec.beq.comp
    (Primrec.option_getD.comp (test.comp .id choose) (.const 0)) (.const 1))

variable {h : ℕ × ℕ × ℕ → Bool}

theorem program (hc : Computable h) :
    ∃ c : Code, ∀ x i t, c.eval (Nat.pair x (Nat.pair i t)) = Part.some (h (x,i,t)).toNat := by
  have pack : Primrec fun n : ℕ => (n.unpair.1,n.unpair.2.unpair) :=
    (Primrec.fst.comp .unpair).pair (Primrec.unpair.comp (Primrec.snd.comp .unpair))
  have total := (Primrec.dom_finite Bool.toNat).to_comp.comp (hc.comp pack.to_comp)
  obtain ⟨c,eq⟩ := Code.exists_code.mp (Partrec.nat_iff.mp total.partrec)
  refine ⟨c,fun x i t => ?_⟩
  rw [eq]
  simp

private theorem visits {c : Code}
    (spec : ∀ x i t, c.eval (Nat.pair x (Nat.pair i t)) = Part.some (h (x,i,t)).toNat)
    (x i : ℕ) (b : Bool) (stable : ∃ N, ∀ t ≥ N, h (x,i,t) = b) :
    let r := Nat.pair (encode c) x
    ∃ k, (command r k).1 = i ∧ ∀ j ≥ k, (command r j).1 = i → (command r j).2 = b := by
  obtain ⟨N,hN⟩ := stable
  have hit : b.toNat ∈ c.eval (Nat.pair x (Nat.pair i N)) := by
    rw [spec,hN N le_rfl]; exact Part.mem_some _
  obtain ⟨T,hT⟩ := Code.evaln_complete.mp hit
  let r := Nat.pair (encode c) x
  refine ⟨Nat.pair i (max T N),by simp [command],?_⟩
  intro j hj col
  change j.unpair.1 = i at col
  have room : max T N ≤ j.unpair.2 := by
    by_contra! lt
    have lt' := Nat.pair_lt_pair_right j.unpair.1 lt
    rw [Nat.pair_unpair,col] at lt'
    exact hj.not_gt lt'
  have test (u : ℕ) : probe (r,j) u = Code.evaln j.unpair.2 c (Nat.pair x (Nat.pair i u)) := by
    simp [probe,r,col]
  have good : (probe (r,j) N).isSome = true := by
    rw [test]
    exact Option.isSome_iff_exists.mpr ⟨_,Code.evaln_mono (by omega) hT⟩
  have lo : N ≤ best (r,j) := Nat.le_findGreatest (Nat.max_le.mp room).2 good
  have ok : (probe (r,j) (best (r,j))).isSome = true :=
    Nat.findGreatest_spec (P := fun u => (probe (r,j) u).isSome = true)
      (Nat.max_le.mp room).2 good
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ok
  have correct := Code.evaln_sound (x := y) ((test _).symm.trans hy)
  rw [spec,Part.mem_some_iff,hN _ lo] at correct
  change ((probe (r,j) (best (r,j))).getD 0 == 1) = b
  rw [hy,correct]
  cases b <;> rfl

/-- Pack the program and row into the *position* instead of the header.
The resulting single sequence of guesses is primitive recursive. -/
theorem universal_columns :
    ∃ f : ℕ × ℕ → Bool, Primrec f ∧ ∀ g, LimitComputable g →
      ∃ e, ∀ x i, ∃ N, ∀ t ≥ N, f (Nat.pair (Nat.pair e x) i,t) = g x i := by
  let f := fun z : ℕ × ℕ => (command z.1.unpair.1 (Nat.pair z.1.unpair.2 z.2)).2
  have addr : Primrec fun z : ℕ × ℕ => z.1.unpair := Primrec.unpair.comp .fst
  refine ⟨f,Primrec.snd.comp (primitive.comp (Primrec.fst.comp addr)
    (Primrec₂.natPair.comp (Primrec.snd.comp addr) .snd)),?_⟩
  rintro g ⟨h,hc,hs⟩
  obtain ⟨c,spec⟩ := program hc
  refine ⟨encode c,fun x i => ?_⟩
  obtain ⟨k,_,later⟩ := visits spec x i _ (hs x i)
  refine ⟨k,fun t ht => ?_⟩
  simp only [f,Nat.unpair_pair]
  exact later _ (ht.trans (Nat.right_le_pair _ _)) (by simp [command])

private def dispatch (a r k : ℕ) :=
  if r = 0 then command a k else (r+1+(command r k).1,(command r k).2)

private theorem dispatch_primrec (a : ℕ) : Primrec₂ (dispatch a) :=
  Primrec.ite (Primrec.eq.comp .fst (.const 0)) (primitive.comp (.const a) .snd)
    ((Primrec.nat_add.comp (Primrec.succ.comp .fst) (Primrec.fst.comp primitive)).pair
      (Primrec.snd.comp primitive))

/-- The unused zero header runs a prescribed computation starting at
position zero. Positive program headers still have the full tape interface. -/
theorem realize_with {f : ℕ × ℕ → Bool} (hf : Computable f) :
    ∃ F : Advice Bool Bool, Nonempty F.IsRtAdvice ∧ IsUniversalTape F ∧
      ∀ i b, (∃ N, ∀ t ≥ N, f (i,t) = b) → SettlesAt F 0 i b := by
  obtain ⟨base,hs⟩ := program (h := fun z => f z.2) (hf.comp .snd)
  let a := Nat.pair (encode base) 0
  obtain ⟨F,rt,run⟩ := Writes.realize _ (dispatch_primrec a)
  refine ⟨F,rt,?_,fun i b h => run 0 i b ?_⟩
  · intro h hc
    obtain ⟨c,spec⟩ := program hc
    have pos : 0 < encode (c.comp Code.id) := by
      apply Nat.pos_of_ne_zero
      intro eq
      have : c.comp Code.id = Code.zero := encode_injective eq
      contradiction
    have same (x i t) : (c.comp Code.id).eval (Nat.pair x (Nat.pair i t)) =
        Part.some (h (x,i,t)).toNat := by simp [Code.eval,spec]
    refine ⟨_,pos,fun x i b s => run _ _ _ ?_⟩
    have ne := (pos.trans_le (Nat.left_le_pair _ x)).ne'
    simpa [dispatch,ne] using visits same x i b s
  · simpa [dispatch,a] using visits (h := fun z => f z.2) hs 0 i b h

/-- One spatial RT machine, chosen before the band or any program. -/
theorem realize : ∃ F : Advice Bool Bool, Nonempty F.IsRtAdvice ∧ IsUniversalTape F := by
  obtain ⟨F,rt,univ,_⟩ := realize_with (Computable.const false)
  exact ⟨F,rt,univ⟩

end Tape

theorem IsUniversalTape.restrict {F : Advice Bool Bool} (univ : IsUniversalTape F) (band : Band) :
    IsUniversalTape (prefixTransform band.selector.lengths F false) := by
  intro h hc
  obtain ⟨e,pos,he⟩ := univ h hc
  exact ⟨e,pos,fun x i b s => (he x i b s).restrict band⟩

theorem universal_tape (band : Band) :
    ∃ A : Advice Bool Bool, IsUniversalTape A ∧ A ∈ prefixLTAdvices band Bool Bool ∧
      (Fields.each A).IsThreeStage ∧ A.IsUniformlyLocallySimulatable := by
  obtain ⟨F,⟨rt⟩,univ⟩ := Tape.realize
  have mem : prefixTransform band.selector.lengths F false ∈ prefixLTAdvices band Bool Bool :=
    ⟨F,false,⟨rt.toLtAdvice⟩,rfl⟩
  exact ⟨_,univ.restrict band,mem,Fields.band_threeStage band rt.toLtAdvice false,
    (prefixLT_subset_singleStageAt band mem).simulatable⟩

end CellularAutomata.Fuel
