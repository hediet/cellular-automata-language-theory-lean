# Time and advice in one-dimensional cellular automata

[![Build and axiom audit](https://github.com/hediet/cellular-automata-language-theory-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/hediet/cellular-automata-language-theory-lean/actions/workflows/ci.yml)
**132 KLOC across 671 Lean files** · [Papers](papers/) · [Formal statements](CellularAutomata/Challenge.lean) · [Proof guide](CellularAutomata/README.md)

A line of identical cells updates in parallel. Each cell sees only itself and its two neighbors. After *n* − 1 rounds, the leftmost cell can first hear from the rightmost letter of an *n*-letter input.

**Can the machine recognize more languages if we give it twice as much time?**

We compare **real time** (RT, *n* − 1 rounds) with **linear time** (LT, 2*n* rounds). Both read the leftmost cell at the specified round, or at round zero on empty input. A subscript gives the input alphabet: 2 for binary, 1 for unary, Σ for any finite nonempty alphabet. Whether RT and LT differ unconditionally has been open since [Smith (1972)](https://doi.org/10.1016/S0022-0000(72)80004-7).

## 1. Weak ETH separates real time from linear time

**Theorem.** Under the weak exponential time hypothesis (Weak ETH), linear-time cellular automata recognize strictly more languages than real-time cellular automata, even over a binary alphabet:

<!-- GitHub's theme may differ from the browser's prefers-color-scheme. -->
<p align="center">
  <a href="papers/figures/separation-light.svg#gh-light-mode-only"><img src="papers/figures/separation-light.svg" width="634" alt="Weak ETH implies QBF is not in DTIME(2 to the power O(√v) times a polynomial in N), which implies RT₂ ≠ LT₂."></a>
  <a href="papers/figures/separation-dark.svg#gh-dark-mode-only"><img src="papers/figures/separation-dark.svg" width="634" alt="Weak ETH implies QBF is not in DTIME(2 to the power O(√v) times a polynomial in N), which implies RT₂ ≠ LT₂."></a>
</p>

Here **QBF** is the problem of deciding the truth of closed quantified Boolean formulas (quantifiers followed by a formula in conjunctive normal form) on a deterministic multitape Turing machine, where *v* is the number of quantifiers and *N* is the input length in bits. **Weak ETH** already rules out this running time for 3-SAT—the special case where every quantifier is existential and every clause has at most three literals—giving the first implication.

**Proof idea.** Suppose RT₂ = LT₂. We show how to run a program on many inputs without paying the full cost of the program for each one. For a block of about √*v* quantifiers, evaluate all assignments to that block together. Combine pairs of answers with OR for an existential quantifier and AND for a universal one. Repeating this for about √*v* blocks gives the forbidden algorithm.

[Paper (PDF)](papers/qbf.pdf) · [Formal theorem](CellularAutomata/Challenge.lean#L56)

## 2. Equality would accelerate sequential computation

**Theorem.** If RT₂ = LT₂, a deterministic multitape Turing machine can solve the circuit orbit problem with a **fixed saving in the exponent**:

<p align="center">
  <a href="papers/figures/orbit-light.svg#gh-light-mode-only"><img src="papers/figures/orbit-light.svg" width="562" alt="RT₂ = LT₂ implies Orbit is in DTIME(2 to the power (1 − η)s times a polynomial in |f| + s)."></a>
  <a href="papers/figures/orbit-dark.svg#gh-dark-mode-only"><img src="papers/figures/orbit-dark.svg" width="562" alt="RT₂ = LT₂ implies Orbit is in DTIME(2 to the power (1 − η)s times a polynomial in |f| + s)."></a>
</p>

for a single constant **η > 0** independent of the circuit, width and endpoints.

**Circuit orbit.** Given a Boolean circuit *f* of description length |*f*| with *s* input bits and *s* output bits, and two *s*-bit strings *x* and *y*, does *y* occur in the sequence *x*, *f*(*x*), *f*(*f*(*x*)), …? Following the orbit directly can take 2<sup>*s*</sup> steps.

**Proof idea.** Unlike the assignments to a block of quantifiers, the inputs to successive circuit evaluations are not known in advance. We guess part of each intermediate state, evaluate all possibilities for the remaining bits together, and check which guesses fit. To keep this affordable, we mark a sparse set of states that can be named with fewer bits and replace long stretches of the orbit by jumps between them. Doing this twice saves enough to cover the cost of simulation on tapes.

[Paper (PDF)](papers/space.pdf) · [Formal theorem](CellularAutomata/Challenge.lean#L69)

## Unconditional results

### Classical equivalences

Write *L*ᴿ for the language obtained by reversing every word in *L*, and RTᴿ for the class of all such reversals of real-time languages. An equality without a subscript means equality **over every finite nonempty alphabet**.

| Result | Theorem |
| :--- | :--- |
| [Reversal](papers/reversal.pdf) | **RT = LT ⇔ RT = RTᴿ**<br>[Ibarra and Jiang (1988)](https://doi.org/10.1016/0304-3975(88)90040-0) characterized equality by closure under reversal. Our proof uses advice elimination and shows why testing binary languages suffices. |
| [One-way characterization](CellularAutomata/results.lean#L344) | **RT = (one-way LT)ᴿ**<br>The [Choffrut–Culik equivalence (1984)](https://doi.org/10.1007/BF00264617) in our orientation: both machines report at the left end, and a one-way cell reads only itself and its right neighbor. |

### A single reversal test

[Mrykhin and Okhotin (2021, Theorem 2)](https://doi.org/10.1007/978-3-030-68195-1_10) already constructed an **LT-complete language** under homomorphisms. Their reduction encodes the simulated machine in every input block.

Our [construction](papers/complete.pdf) gives one explicit binary real-time machine *U* such that

**RT = LT ⇔ RT₂ = LT₂ ⇔ *L*(*U*)ᴿ ∈ RT₂.**

In other words, instead of reversing every real-time language, it suffices to reverse **one**. Its reversal is complete for LT₂ under [projections that preserve real time](CellularAutomata/Challenge.lean#L45). Only the header depends on the simulated machine. Each input bit is copied once, in order, into the same position in a byte.

### Advice and real time

**Advice** gives each input cell one extra letter, which may depend on the entire word. Advice is **weakly RT-closed** if every real-time test using it has a real-time replacement on the original input. It is **RT-closed** if this remains true when the input carries arbitrary extra information that the advice ignores.

| Result | Theorem |
| :--- | :--- |
| [Trace composition](papers/traces.pdf) | **∀ compatible *A*, *B*, ∃ *C* : *T*<sub>*C*</sub> = *T*<sub>*B*</sub> ∘ *T*<sub>*A*</sub>**<br>The trace *T*<sub>*A*</sub> is the word *A* emits at the leftmost cell, one letter per round. One machine can produce the composed trace without delaying any letter. |
| [Pairing](papers/advice.pdf) | **RT<sub>Σ</sub> = LT<sub>Σ</sub> ⇔ pairing over Σ is weakly RT-closed**<br>Pairing packs consecutive letters at the left end and fills unused positions with blanks. For example, *abcde* gives *(ab)(cd)(e–)(––)(––)*. |
| [Unary middle](papers/advice.pdf) | **RT₁ = LT₁ ⇔ the middle mark is weakly RT-closed**<br>On unary words, mark position ⌊*n*/2⌋, counting from one. There is no mark for lengths zero and one. |
| [Two-stage advice](papers/advice.pdf) | **Two-stage ⇔ weakly RT-closed ∧ finite RT disclosure**<br>Two-stage means a trace followed by a right-to-left finite-state scan. Finite RT disclosure means such a scan can recover the advice from the answers to a fixed finite set of advised real-time tests on each prefix. |
| [Fractional prefixes](papers/fractional.pdf) | **For every rational 0 ≤ *a* < *b* < 1, there is a cut ℓ with *an* < ℓ(*n*) < *bn* eventually, such that every linear-time transformation of the selected prefix is RT-closed.**<br>The same cut works for every transformation. Pad its output to length *n* with blanks. The result holds even alongside a full real-time trace. |
| [Strict hierarchy](papers/fractional.pdf) | **Two-stage advice ⊊ one fractional stage**<br>A fractional stage allows a computation on the selected prefix alongside the trace before the backward scan. It can mark position ⌊log₂ *n*⌋. No two-stage machine can do this, even on unary input. |
| [Fractional composition](CellularAutomata/proofs/advice_theory/fractional/collapse.lean) | **One fractional stage = finitely many fractional stages.** Compositions and parallel branches may each choose their own band. A single stage in a possibly different band suffices. |
| [Fieldwise prefixes](CellularAutomata/proofs/advice_theory/fields/prefix.lean) | **One fractional cut works independently on arbitrarily many fields.** Only starts are needed, not lengths or cuts. Each isolated linear-time transformation is padded within its field. One locally clocked packet layer suffices. |
| [Overlapping jobs](CellularAutomata/proofs/advice_theory/intervals/colors.lean) | **Fixed finite colors permit overlapping linear-time jobs.** Within each color jobs are disjoint, tags must be RT-closed, and job length is bounded by a constant times the remaining global tail plus a constant. |
| [Uniform simulation](papers/uniform.pdf) | **Finite stages ⊆ uniformly simulatable ⊆ RT-closed**<br>Both finite-stage constructions admit a local simulation chosen before seeing the machine that uses the advice, without inspecting its states. |
| [Chunked advice](CellularAutomata/results.lean#L1758) | **On unary input, chunked = uniformly simulatable**, for every finite nonempty output alphabet. A backward scan of a real-time trace emits a bounded word per position, possibly empty. Only the concatenation must have the original length. [Under RT₂ = LT₂](CellularAutomata/results.lean#L1722), the equality holds for all input alphabets. |
| [Interval test](CellularAutomata/proofs/advice_theory/intervals/menu.lean) | **One binary reversal test characterizes chunking and uniform simulation of all LT jobs** on a disjoint schedule independent of their data. A prefix menu for that test transfers at the same slope to every job, even a noncomputable one. |
| [Length-only separation](CellularAutomata/proofs/advice_theory/fuel/lengths.lean) | **Finite fractional stages ⊊ uniformly simulatable**, even on unary input, whenever there are at least two output letters. One locally clocked packet layer can show every binary pattern in a late window just by varying the length. |
| [Programmable advice](CellularAutomata/proofs/advice_theory/fuel/streams.lean) | **Exactly the limit-computable streams** can appear as the eventual values at fixed cells. The moving window can still show every pattern. Convergence does not give a computable time to read the answer. |
| [Compiler lower bound](papers/uniform.pdf) | **The middle mark is not uniformly simulatable, even on unary inputs.**<br>This rules out a single compiler for all machines. It leaves open whether each machine separately can dispense with the mark. |

**Related work.** [Grandjean, Richard and Terrier (Proposition 13)](https://arxiv.org/abs/1208.2764) study composition when all cells output simultaneously, rather than one cell emitting a trace. [Grandjean and Poupet (Theorem 6)](https://arxiv.org/abs/1610.00331) eliminate a mark when the recognizer works for every position in a fractional interval. The fractional-prefix theorem above chooses one cut in that interval and allows an entire linear-time computation on the prefix.

[Proof guide and further characterizations](CellularAutomata/README.md) · [Full theorem catalog](CellularAutomata/results.lean) · [Open questions](CellularAutomata/open_questions.lean)

<details>
<summary>Rebuild the papers and README figures</summary>

```sh
sh papers/build.sh          # pdfLaTeX, AMS packages, Palatino, microtype
sh papers/render-bounds.sh  # README figures; also requires pdftocairo
```

</details>

## Verification

Run `lake build` with [elan](https://github.com/leanprover/elan). The [axiom audit](CellularAutomata.lean) checks every imported project declaration, allowing only `propext`, `Classical.choice` and `Quot.sound`. [CI](.github/workflows/ci.yml) also replays the main proofs in the kernel. [Independent verification instructions →](CellularAutomata/README.md#verification)

The development and exposition were produced with AI assistance. The synchronization proof includes a [port of Jean Duprat's formalization](CellularAutomata/proofs/constructions/fssp_mazoyer/jean_duprat/) of Mazoyer's firing squad solution, distributed under [LGPL 2.1](CellularAutomata/proofs/constructions/fssp_mazoyer/jean_duprat/COPYING).
