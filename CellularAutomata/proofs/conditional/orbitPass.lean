import CellularAutomata.proofs.conditional.orbitClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort

/-! Quantitative generation calculus. `Fast e` charges a single
exponential factor `2^e` times a polynomial in the *original* input
length. Only linear passes are composed on exponentially long streams. -/

namespace CellularAutomata.Separation.Orbit
open Turing.MultiTapeTM
noncomputable section

variable {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
  {e d t u : α → ℕ} {f : α → β} {g : α → γ}

def Fits (ea : α ↪ List Bool) (e t : α → ℕ) : Prop :=
  ∃ p, PolyBounded (fun a => (ea a).length) p ∧ ∀ a, t a ≤ 2^(e a) * p a

namespace Fits

theorem poly (ht : PolyBounded (fun a => (ea a).length) t) : Fits ea e t :=
  ⟨t, ht, fun _ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)⟩

theorem const (n : ℕ) : Fits ea e (fun _ => n) := poly (.const n)

theorem exp : Fits ea e (fun a => 2^(e a)) :=
  ⟨_, .const 1, fun _ => (Nat.mul_one _).ge⟩

theorem mono (ht : Fits ea e t) (le : ∀ a, u a ≤ t a) : Fits ea e u := by
  obtain ⟨p, hp, bound⟩ := ht
  exact ⟨p, hp, fun a => (le a).trans (bound a)⟩

theorem raise (ht : Fits ea e t) (le : ∀ a, e a ≤ d a) : Fits ea d t := by
  obtain ⟨p, hp, bound⟩ := ht
  exact ⟨p, hp, fun a => (bound a).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le a)))⟩

theorem add (ht : Fits ea e t) (hu : Fits ea e u) : Fits ea e (fun a => t a + u a) := by
  obtain ⟨p, hp, bt⟩ := ht
  obtain ⟨q, hq, bu⟩ := hu
  refine ⟨_, hp.add hq, fun a => ?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add (bt a) (bu a)

theorem mul (ht : Fits ea e t) (hu : PolyBounded (fun a => (ea a).length) u) :
    Fits ea e (fun a => t a * u a) := by
  obtain ⟨p, hp, bt⟩ := ht
  exact ⟨_, hp.mul hu, fun a => by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (bt a)⟩

theorem scale (ht : Fits ea e t) (hu : PolyBounded (fun a => (ea a).length) u) :
    Fits ea e (fun a => u a * t a) :=
  (ht.mul hu).mono fun _ => (Nat.mul_comm ..).le

theorem charged (ht : Fits ea e t) :
    ∃ c d, ∀ a, t a ≤ c * 2^(e a) * ((ea a).length+1)^d := by
  obtain ⟨p, hp, bt⟩ := ht
  obtain ⟨c,d,bound⟩ := hp.exists_le
  exact ⟨c,d,fun a => (bt a).trans (by
    rw [Nat.mul_comm c, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (bound a))⟩

end Fits

def Linear (f : α → β) (ea : α ↪ List Bool) (eb : β ↪ List Bool) :=
  ∃ S, ComputableInO f ea eb (fun a => (ea a).length) S

namespace Linear

theorem id : Linear (fun a => a) ea ea := ⟨_, .id'⟩
theorem const (b : β) : Linear (fun _ => b) ea eb := ⟨_, .const b⟩
theorem fst : Linear Prod.fst (encProd ea eb) ea := ⟨_, .fst _ _⟩
theorem snd : Linear Prod.snd (encProd ea eb) eb := ⟨_, .snd _ _⟩

theorem comp {k : β → γ} (hk : Linear k eb ec) (hf : Linear f ea eb) :
    Linear (fun a => k (f a)) ea ec := by
  obtain ⟨_, k⟩ := hk
  obtain ⟨_, m⟩ := hf
  obtain ⟨c, bound⟩ := m.length_le_time
  refine ⟨_, (k.comp' m).weaken ⟨c+1, fun a => ?_⟩ (.refl _)⟩
  dsimp only
  rw [Nat.succ_mul]
  have := bound a
  omega

theorem pair (hf : Linear f ea eb) (hg : Linear g ea ec) :
    Linear (fun a => (f a, g a)) ea (encProd eb ec) := by
  obtain ⟨_, m⟩ := hf
  obtain ⟨_, n⟩ := hg
  exact ⟨_, (m.prod n).weaken ⟨2, fun _ => by dsimp only; omega⟩ (.refl _)⟩

theorem append {l r : α → List β} (hl : Linear l ea (encList eb)) (hr : Linear r ea (encList eb)) :
    Linear (fun a => l a ++ r a) ea (encList eb) := by
  obtain ⟨_, m⟩ := hl
  obtain ⟨_, n⟩ := hr
  exact ⟨_, (m.listAppend' n).weaken ⟨2, fun _ => by dsimp only; omega⟩ (.refl _)⟩

theorem substitute [Finite β] [Finite γ] (write : β → List γ) :
    Linear (List.flatMap write) (wordEnc β) (wordEnc γ) := by
  obtain ⟨d, stream⟩ := computableInO_streamFlatMapWith
    (encP := encBool) (encA := encFinite β) (encB := encFinite γ)
    (fun p => write p.2) (.of_finite _)
  have setup := (ComputableInO.const (encIn := wordEnc β) (encMid := encBool) false).prod
    ComputableInO.id'
  refine ⟨_, (stream.comp' setup).weaken ⟨(1+Nat.card β+1)^d + 6, fun xs => ?_⟩ (.refl _)⟩
  have small : listMax (fun b => (encFinite β b).length) xs ≤ Nat.card β :=
    listMax_le fun b _ => (length_encFinite_lt b).le
  have fit := Nat.mul_le_mul (Nat.succ_le_succ (length_le_length_encList (encFinite β) xs))
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add_left small 1)) d)
  simp only [encStateStream, length_encProd, show (encBool false).length = 1 by rfl, wordEnc]
  rw [Nat.add_mul (_^d) 6, Nat.mul_comm (_^d)]
  simp only [Nat.succ_eq_add_one] at fit
  omega

theorem flatMap [Finite β] [Finite γ] {xs : α → List β}
    (hx : Linear xs ea (wordEnc β)) (write : β → List γ) :
    Linear (fun a => (xs a).flatMap write) ea (wordEnc γ) :=
  (substitute write).comp hx

theorem map [Finite β] [Finite γ] {xs : α → List β}
    (hx : Linear xs ea (wordEnc β)) (write : β → γ) :
    Linear (fun a => (xs a).map write) ea (wordEnc γ) := by
  simp_rw [List.map_eq_flatMap]
  exact hx.flatMap _

end Linear

def Fast (e : α → ℕ) (f : α → β) (ea : α ↪ List Bool) (eb : β ↪ List Bool) :=
  ∃ T S, Fits ea e T ∧ ComputableInO f ea eb T S

namespace Fast

theorem poly (hf : ComputableInPolyTime f ea eb) : Fast e f ea eb := by
  obtain ⟨_,_,time,_,m⟩ := hf.exists_computableInO
  exact ⟨_,_,.poly time,m⟩

theorem const (b : β) : Fast e (fun _ => b) ea eb := poly (.const _)

theorem length (hf : Fast e f ea eb) : Fits ea e (fun a => (eb (f a)).length) := by
  obtain ⟨_,_,time,m⟩ := hf
  obtain ⟨c, bound⟩ := m.length_le_time
  exact ((time.add (.const 1)).scale (.const c)).mono bound

theorem word [Finite β] {xs : α → List β} (hx : Fast e xs ea (wordEnc β)) :
    Fits ea e (fun a => (xs a).length) :=
  hx.length.mono fun _ => length_le_length_encList _ _

theorem raise (hf : Fast e f ea eb) (le : ∀ a, e a ≤ d a) : Fast d f ea eb := by
  obtain ⟨_,_,time,m⟩ := hf
  exact ⟨_,_,time.raise le,m⟩

theorem thenDo {k : β → γ} (hf : Fast e f ea eb) (hk : Linear k eb ec) :
    Fast e (fun a => k (f a)) ea ec := by
  have len := hf.length
  obtain ⟨_,_,time,m⟩ := hf
  obtain ⟨_,n⟩ := hk
  exact ⟨_,_,time.add len,n.comp' m⟩

theorem pair (hf : Fast e f ea eb) (hg : Fast e g ea ec) :
    Fast e (fun a => (f a,g a)) ea (encProd eb ec) := by
  obtain ⟨_,_,tf,m⟩ := hf
  obtain ⟨_,_,tg,n⟩ := hg
  exact ⟨_,_,tf.add tg,m.prod n⟩

theorem append {l r : α → List β} (hl : Fast e l ea (encList eb)) (hr : Fast e r ea (encList eb)) :
    Fast e (fun a => l a ++ r a) ea (encList eb) := by
  obtain ⟨_,_,tl,m⟩ := hl
  obtain ⟨_,_,tr,n⟩ := hr
  exact ⟨_,_,tl.add tr,m.listAppend' n⟩

theorem iterate [Inhabited β] {round : β → β} {n : α → ℕ}
    (hf : Fast e f ea eb) (hn : ComputableInPolyTime n ea encUnary)
    (step : Linear round eb eb) (state : ∃ bound, Fits ea e bound ∧
      ∀ a i, i ≤ n a → (eb (round^[i] (f a))).length ≤ bound a) :
    Fast e (fun a => round^[n a] (f a)) ea eb := by
  have counter := ComputableInPolyTime.unary_to_binary.comp hn
  obtain ⟨_,_,time,_,count⟩ := counter.exists_computableInO
  obtain ⟨_,_,init,start⟩ := hf
  obtain ⟨S, run⟩ := step
  obtain ⟨bound, fit, size⟩ := state
  let space (a : α) := (Finset.range (n a+1)).sup (fun i => S (round^[i] (f a)))
  have loops := ComputableInO.iterate count start run size (Q := space)
    (fun a i hi => Finset.le_sup (f := fun j => S (round^[j] (f a)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) size
  have extra := (counter.polyBounded_length.add (.const 1)).pow 2
  exact ⟨_,_, ((Fits.poly time).add init).add (((fit.add fit).add (.poly extra)).scale
    (hn.polyBounded.add (.const 1))), loops⟩

end Fast

/-- A context is a linear transformation of the child and precomputed
static data. Store that data once, not once per level of the power. -/
def Context (e : α → ℕ) (f : α → Code → β) (ea : α ↪ List Bool) (eb : β ↪ List Bool) :=
  ∃ (σ : Type) (_ : Inhabited σ) (es : σ ↪ List Bool) (store : α → σ) (use : σ × Code → β),
    Fast e store ea es ∧ Linear use (encProd es (wordEnc Op)) eb ∧
      ∀ a code, use (store a,code) = f a code

namespace Context
variable {F : α → Code → β} {G : α → Code → γ}

theorem child : Context e (fun _ code => code) ea (wordEnc Op) :=
  ⟨Bool,inferInstance,encBool,fun _ => false,Prod.snd,.const _,.snd,fun _ _ => rfl⟩

theorem fixed [Inhabited β] (hf : Fast e f ea eb) : Context e (fun a _ => f a) ea eb :=
  ⟨β,inferInstance,eb,f,Prod.fst,hf,.fst,fun _ _ => rfl⟩

theorem constant [Inhabited β] (b : β) : Context e (fun _ _ => b) ea eb :=
  fixed (.const b)

theorem raise (hf : Context e F ea eb) (le : ∀ a, e a ≤ d a) : Context d F ea eb := by
  obtain ⟨σ,i,es,s,use,hs,hu,spec⟩ := hf
  exact ⟨σ,i,es,s,use,hs.raise le,hu,spec⟩

theorem pair (hf : Context e F ea eb) (hg : Context e G ea ec) :
    Context e (fun a c => (F a c,G a c)) ea (encProd eb ec) := by
  obtain ⟨σ, i, es, s, use, hs, hu, spec⟩ := hf
  obtain ⟨τ, j, et, t, run, ht, hr, correct⟩ := hg
  refine ⟨σ × τ, inferInstance, encProd es et, _, _, hs.pair ht,
    (hu.comp ((Linear.fst.comp .fst).pair .snd)).pair
      (hr.comp ((Linear.snd.comp .fst).pair .snd)), ?_⟩
  exact fun a c => Prod.ext (spec a c) (correct a c)

theorem thenDo {k : β → γ} (hf : Context e F ea eb) (hk : Linear k eb ec) :
    Context e (fun a c => k (F a c)) ea ec := by
  obtain ⟨σ,i,es,s,use,hs,hu,spec⟩ := hf
  exact ⟨σ,i,es,s,_,hs,hk.comp hu,fun a c => congrArg k (spec a c)⟩

theorem append {l r : α → Code → List β} (hl : Context e l ea (encList eb))
    (hr : Context e r ea (encList eb)) :
    Context e (fun a c => l a c ++ r a c) ea (encList eb) :=
  (hl.pair hr).thenDo (Linear.fst.append .snd)

theorem apply {init : α → Code} (hf : Context e F ea eb) (hi : Fast e init ea (wordEnc Op)) :
    Fast e (fun a => F a (init a)) ea eb := by
  obtain ⟨_,_,_,_,_,data,run,spec⟩ := hf
  simpa only [spec] using (data.pair hi).thenDo run

theorem iterate {step : α → Code → Code} {init : α → Code} {n : α → ℕ}
    (ctx : Context e step ea (wordEnc Op)) (hi : Fast e init ea (wordEnc Op))
    (hn : ComputableInPolyTime n ea encUnary)
    (sizes : ∃ b, Fits ea e b ∧ ∀ a i, i ≤ n a → ((step a)^[i] (init a)).length ≤ b a) :
    Fast e (fun a => (step a)^[n a] (init a)) ea (wordEnc Op) := by
  obtain ⟨σ,inst,es,store,use,gen,execute,spec⟩ := ctx
  let round := fun q : σ × Code => (q.1,use q)
  have eq (a : α) (i : ℕ) :
      round^[i] (store a,init a) = (store a,(step a)^[i] (init a)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp [round,spec]
  obtain ⟨b,fit,bound⟩ := sizes
  have run := (gen.pair hi).iterate (round := round) hn (Linear.fst.pair execute)
    ⟨_,((gen.length.scale (.const 2)).add (.const 1)).add
      (fit.mul (.const (2 * Nat.card Op + 1))), fun a i hi => by
        rw [eq, length_encProd]
        exact Nat.add_le_add le_rfl (Tape.word_length_le _ (bound a i hi))⟩
  simpa only [eq] using run.thenDo Linear.snd

end Context
end
end CellularAutomata.Separation.Orbit
