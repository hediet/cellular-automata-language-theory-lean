import CellularAutomata.proofs.advice_theory.chunks.indexed.compiler
import CellularAutomata.proofs.advice_theory.chunks.indexed.history
import CellularAutomata.proofs.advice_theory.chunks.indexed.label

/-!
# From uniform simulation to chunked advice under binary collapse

Search the words at the labelled frame sites, but count *sites* for
each quantile test. Equal words at different sites cast separate votes.
Neither the label nor the votes depend on a continuation of the prefix.
-/

namespace CellularAutomata

open UniformLocal.Pace UniformLocal.Pace.Visibility

namespace Indexed.Voting

open MenuTests

set_option linter.concreteInstances false
set_option synthInstance.maxSize 2048

variable {α β X : Type} [Alphabet α] [Alphabet β] [Alphabet X] [Collapsed]
    (T U : Machine α β) {p : Word X → Word α} {i : Word X → ℕ}

private theorem vote (w : Row p) (t : Qty i) (d : Frame.Address U) :
    Row fun x => Ballot.vote T U (p x) (i x,d) :=
  ((History.read U (tagged T w) (cut T w) t d).map Prod.snd).take w.length

private theorem candidates (w : Row p) :
    Search fun x => (Ballot.sites U (p x).length).image (Ballot.vote T U (p x)) := by
  constructor
  intro Y _ π P test
  have v := w.lift π
  refine (v.length.ex (P := fun x t => ∃ d, P x (Ballot.vote T U (p (x.map π)) (t,d)))
    fun σ t => Test.any fun d => test σ (vote T U (v.lift σ) t d)).congr fun x => ?_
  rw [Finset.exists_mem_image,Prod.exists]
  simp only [Ballot.sites,Finset.mem_product,Finset.mem_range,Finset.mem_univ,and_true,
    exists_and_left]

private theorem crossing (w : Row p) (b j : ℕ) :
    Search fun x => Quantiles.crossing (Ballot.sites U (p x).length) (Ballot.vote T U (p x)) b j := by
  refine (candidates T U w).filter ?_
  intro Y _ y π r
  let q := fun z : Word Y => p (z.map π)
  have v := w.lift π
  have size : Qty fun z => (Ballot.sites U (q z).length).card :=
    (v.length.mul (Fintype.card (Frame.Address U))).congr fun z _ => by
      rw [Ballot.sites,Finset.card_product,Finset.card_range,Finset.card_univ,Nat.mul_comm]
  let f := fun z => Ballot.vote T U (q z)
  have low := v.length.product_count (fun z s => f z s <+: y z ∧ (f z s).length < (y z).length)
    fun d => by
      intro Z _ i σ t
      have a := vote T U (v.lift σ) t d
      exact (a.pre (r.lift σ)).conj (a.length.lt (r.lift σ).length)
  have high := v.length.product_count (fun z s => f z s <+: y z)
    fun d => fun σ t => (vote T U (v.lift σ) t d).pre (r.lift σ)
  have below := v.length.product_count (fun z s => y z <+: f z s)
    fun d => fun σ t => (r.lift σ).pre (vote T U (v.lift σ) t d)
  have target := size.mul (j+1)
  exact ((low.mul b).lt target).conj ((target.le (high.mul b)).conj (size.le (below.mul b)))

theorem family {A : Advice α β} (cl : A.rt_closed) : Family (Ballot.menu T U A) := by
  intro X _ p w
  have menu := Search.finite (Finset.range (Ballot.scale U))
    (fun x => Quantiles.crossing (Ballot.sites U (p x).length) (Ballot.vote T U (p x))
      (Ballot.scale U)) (crossing T U w _)
  exact (menu.insert (w.advised cl)).insert Row.empty

end Indexed.Voting

theorem Advice.chunked_iff_uniform_of_collapse {α β : Type} [Alphabet α] [Alphabet β]
    (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool)) (A : Advice α β) :
    A.IsChunked ↔ A.IsUniformlyLocallySimulatable := by
  refine ⟨Advice.IsChunked.uniform,fun h => ?_⟩
  let _ : Indexed.Collapsed := ⟨collapse⟩
  obtain ⟨T,U,predict⟩ := Ballot.of_uniform h
  exact (Indexed.chunked_of_family collapse h.toRtClosed (Ballot.size T U A) predict
    (Indexed.Voting.family T U h.toRtClosed)).chunked

end CellularAutomata
