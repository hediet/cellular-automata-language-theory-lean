import CellularAutomata.proofs.conditional.orbitTables

/-! Charge the entire program on the ordinary encoding of the circuit
and endpoints. Only the fine layer is iterated a nonconstant number
of times, with a length recurrence independent of machine constants. -/

namespace CellularAutomata.Separation.Orbit
open Cslib Turing.MultiTapeTM ComputableInPolyTime Clock Landmarks Registers
noncomputable section

namespace Generator

variable (C : CA_rt Token) (k : ℕ)

def width (p : Instance) := block k p.1
def base (p : Instance) := (raw k+1)*width k p
def limit (p : Instance) := budget k * width k p

private theorem increase (p : Instance) : base k p ≤ limit k p :=
  Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

private theorem width_poly : ComputableInPolyTime (width k) encoding encUnary := by
  open Circuits in
    have input : ComputableInPolyTime (fun p : Instance =>
        ((p.1,p.2.1.code),List.ofFn p.2.2.1,List.ofFn p.2.2.2)) encoding
        (encProd (encProd encUnary Boolean.encCode) (encProd encBits encBits)) :=
      .of_eq fun _ => rfl
    have quotient := (unary_div_const (D k)).comp input.fst'.fst'
    exact (quotient.unary_add' (.const (D k))).unary_add' (.const 4)

private theorem scale (c : ℕ) :
    ComputableInPolyTime (fun p => c * width k p) encoding encUnary :=
  (ComputableInPolyTime.const c).unary_mul' (width_poly k)

private theorem outer : ComputableInPolyTime (fun p : Instance => outerHigh k p.1)
    encoding encUnary :=
  ((scale k (2 * stretch k * (k+1))).unary_add' (.const (D k))).unary_add' (.const 2)

private theorem cut : ComputableInPolyTime (fun p =>
    graphs k * seedWidth (raw k * width k p) (fine k * width k p)) encoding encUnary := by
  have low := scale k (raw k)
  have sum := low.unary_add' (scale k (fine k))
  exact (ComputableInPolyTime.const _).unary_mul' ((sum.unary_sub' (.const 1)).unary_add' low)

variable {g : Instance → ℕ}

private theorem raw_fast (hg : ComputableInPolyTime g encoding encUnary) :
    Fast (base k) (fun p => Raw.program (D k) (2^width k p * 2^(raw k*width k p))
      ((raw k*width k p,fine k*width k p,g p),p)) encoding (wordEnc Op) := by
  have low := scale k (raw k)
  have args := (low.prod ((scale k (fine k)).prod hg)).prod (ComputableInPolyTime.id' (encIn := encoding))
  have count := (binary_two_pow.comp (width_poly k)).binary_mul' (binary_two_pow.comp low)
  have fit : Fits encoding (base k) (fun p => 2^width k p * 2^(raw k*width k p)) := by
    refine Fits.exp.mono fun p => ?_
    rw [base, Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
  exact (Fast.poly ((Raw.initCode _).gen.comp args)).append
    ((Fast.repeatShort count fit ((Raw.stepCode _).gen.comp args)).append
      (.poly ((Raw.finishCode _).gen.comp args)))

private theorem fine_plan :
    Power.Plan encoding (base k) (fun _ => fan k-1)
      (fun p => fine k*width k p - raw k*width k p)
      (fun p => raw k*width k p + D k + 3) := by
  have high := (scale k (fine k)).unary_sub' (scale k (raw k))
  have low := ((scale k (raw k)).unary_add' (.const (D k))).unary_add' (.const 3)
  refine ⟨.const _,high,low,(ComputableInPolyTime.const _).unary_mul' high,?_,?_⟩
  · refine (Fits.exp.scale (.const (fan k-1+1))).mono fun p => ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (low_table k p.1))
  · intro p
    have eq := guesses k p.1 0
    simp only [Nat.add_zero] at eq
    exact le_trans eq.le (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem coarse_plan (hk : 1 ≤ k) :
    Power.Plan encoding (limit k) (fun p => 2^width k p-1) (fun _ => 0)
      (fun p => D k + coarse k*width k p + 2) := by
  have slots := (binary_two_pow.comp (width_poly k)).binary_sub' (.const 1)
  have low := ((ComputableInPolyTime.const (D k)).unary_add' (scale k (coarse k))).unary_add'
    (.const 2)
  refine ⟨slots,.const _,low,?_,?_,by simp⟩
  · simp only [Nat.mul_zero]
    exact .const _
  · refine Fits.exp.mono fun p => ?_
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _), ← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold limit width
    have := coarse_table k p.1 hk
    omega

private theorem fine_fast (hk : 1 ≤ k) (fit : Power.growth C < 2^k)
    (hg : ComputableInPolyTime g encoding encUnary) {child : Instance → Code}
    (hc : Fast (base k) child encoding (wordEnc Op)) :
    Fast (limit k) (fun p => power C (fan k) (depth k*width k p)
      (fine k*width k p - raw k*width k p) (raw k*width k p+D k+3) (g p) (child p))
      encoding (wordEnc Op) := by
  obtain ⟨ctx, overhead, cost, growth⟩ := (fine_plan k).layer C hg
  obtain ⟨poly, short, init⟩ := hc.word.add cost
  refine (ctx.raise (increase k)).iterate (hc.raise (increase k)) (scale k (depth k))
    ⟨_,Fits.exp.mul short,fun p i hi => ?_⟩
  let step := Power.layer C (fan k-1) (fine k*width k p - raw k*width k p)
    (raw k*width k p+D k+3) (g p)
  have bound := fine_length k p.1 hk (fun j => (step^[j] (child p)).length)
    _ (overhead p) (poly p) fit (init p) (fun j _ => by
      rw [Function.iterate_succ_apply']
      exact growth p _)
  exact (Nat.le_add_right _ _).trans (bound i hi)

private theorem coarse_fast (hk : 1 ≤ k) (hg : ComputableInPolyTime g encoding encUnary)
    {child : Instance → Code} (hc : Fast (limit k) child encoding (wordEnc Op)) (d : ℕ) :
    Fast (limit k) (fun p => power C (2^width k p) d 0 (D k+coarse k*width k p+2)
      (g p) (child p)) encoding (wordEnc Op) := by
  induction d with
  | zero => exact hc
  | succ d ih =>
    simp only [power, Function.iterate_succ_apply']
    exact ((coarse_plan k hk).layer C hg).1.apply ih

private theorem seeded (hk : 1 ≤ k) (fit : Power.growth C < 2^k)
    (hg : ComputableInPolyTime g encoding encUnary) :
    Fast (limit k) (fun p => seededProgram C k p (g p)) encoding (wordEnc Op) := by
  have a := outer k
  have b := scale k (coarse k)
  have shape := a.prod (b.prod (hg.prod (cut k)))
  have setup := Fine.beforeCode.gen.comp ((a.unary_add' b).prod hg)
  have finish := (Fine.afterCode (D k)).gen.comp shape
  have walk := (Fast.const [openInput]).append
    (((Fast.poly setup).append (raw_fast k hg)).append (.poly finish))
  have inner := fine_fast C k hk fit hg walk
  have size := ((ComputableInPolyTime.const (D k)).unary_add' b).unary_add' (.const 2)
  have query := Power.invoke_fast C ((a.unary_add' b).unary_add' (.const 1)) hg
    (size.unary_add' size) inner
  have jump := (Fast.const [openInput]).append
    (((Fast.poly ((Coarse.beforeCode (D k)).gen.comp shape)).append query).append
      (.poly ((Coarse.afterCode (D k)).gen.comp shape)))
  have result := coarse_fast C k hk hg jump (D k)
  have start := (prepareCode.gen.comp (size.prod hg)).listAppend'
    (close_poly (size.unary_add' (size.unary_add' hg)))
  exact (Fast.const [openInput]).append (((Fast.poly start).append result).append (.const [_]))

private theorem seeds (n : ℕ) {child : Instance → Code}
    (hc : Fast (limit k) child encoding (wordEnc Op)) :
    Fast (limit k) (fun p => eliminate C (width k p) n (child p)) encoding (wordEnc Op) := by
  induction n generalizing child with
  | zero => exact hc
  | succ n ih =>
    have cat := Fast.catalogue (e := limit k) (width_poly k) fun p =>
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos (raw k))).trans (increase k p)
    exact ih ((Context.quantify C (scale k n) (width_poly k) cat .child).apply hc)

theorem generate (hk : 1 ≤ k) (fit : Power.growth C < 2^k) :
    Fast (limit k) (program C k) encoding (wordEnc Op) :=
  seeds C k (blockCount k) (seeded C k hk fit (scale k (blockCount k)))

end Generator

theorem accelerate (C : CA_rt Token) (ordered : Query.Ordered C) (search : Search C)
    (k : ℕ) (hk : 1 ≤ k) (fit : Power.growth C < 2^k) :
    Complexity.DecidableInExpTime language encoding Sigma.fst (1 - 1 / D k) := by
  have gen := Generator.generate C k hk fit
  have size := gen.word.add (.const 1)
  obtain ⟨_,_,time,run⟩ := gen
  obtain ⟨c,d,bound⟩ := (time.add size).charged
  refine decide_of_generator k hk (c := c) (d := d) (run.mono_le ?_ (fun _ => le_rfl))
    (fun p => (Nat.le_add_left _ _).trans (bound p)) (program_test C ordered search k)
  intro p
  exact ((Nat.le_add_right _ _).trans (bound p)).trans (Nat.le_self_pow (by decide) _)

end
end CellularAutomata.Separation.Orbit
