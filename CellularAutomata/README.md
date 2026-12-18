# Guide to the proofs

Start with the [16 statements](Challenge.lean), their [definitions](Model.lean) and the corresponding [proofs](Solution.lean). [results.lean](results.lean) is the broader catalog, including the advice classes, geometry and unconditional constructions. The imported [open questions](open_questions.lean) are recorded as propositions to investigate, not axioms assumed by the proofs.

## Conditional theorems

The [public statements](Challenge.lean#L56) use [CSLib Frontier's clock definitions](https://github.com/cslib-community/cslib-frontier/blob/35d59c1216b1d28751a3193273e1edf550c1c105/CslibFrontier/Computability/Automata/Cellular.lean). In the [QBF model](Model.lean#L88), `Prenex.language` consists of the true formulas, `Prenex.encoding` encodes the input in binary, and `Prenex.binders` counts the quantifiers. The power `1/2` gives the square-root exponent.

```lean
open Cslib.Automata.CA Cslib.Complexity

def QBFHardness : Prop :=
  ¬DecidableInPowerExpTime Prenex.language Prenex.encoding Prenex.binders (1/2)

theorem qbf_hard_of_weakETH : WeakETH → QBFHardness
theorem ne_of_qbf_hard : QBFHardness → realTime Bool ≠ linearTime Bool
```

In the [orbit model](Model.lean#L91), `Sigma.fst` extracts the state width in bits. The [proof](Solution.lean#L177) gives one constant for all circuits.

```lean
theorem orbit_speedup (h : realTime Bool = linearTime Bool) :
    ∃ c : ℕ, 1 < c ∧ DecidableInExpTime Orbit.language Orbit.encoding Sigma.fst (1 - 1 / c)
```

## Machines and clocks

The internal [automaton model](defs.lean) allows a changing exterior and noninjective letter initialization. [Frontier equivalence](proofs/language/frontier_equivalence.lean) proves equality of the language classes, not an identification of state types. [Linear speedup](proofs/constructions/linear_time_speedup.lean) relates linear clocks to twice the real-time deadline. The [alternative characterization](results.lean#L344) identifies real time with the reversals of one-way linear-time languages under the specified observation convention.

**From binary to arbitrary alphabets.** [Binary collapse implies collapse on every finite nonempty alphabet](Solution.lean#L108). The papers on QBF and orbits prove this directly by expanding and packing pairs at the two exact clocks. [Lean](proofs/conditional/binary.lean) reuses the reversal theorem instead: binary collapse gives ordinary reversal closure, pair coding lifts that closure to all alphabets, and [Ibarra–Jiang](proofs/rt_eq_2n_iff_rt_eq_rt_rev/rt_eq_2n_iff_rt_eq_rt_rev.lean) gives collapse. The fresh padding symbol is why that proof needs larger alphabets: pad on the right, reverse, [remove the left padding](proofs/rt_eq_2n_iff_rt_eq_rt_rev/lx_rt_implies_rt.lean), then reverse again.

## Advice

The arrows below are proved inclusions. Both strict inclusions hold with Boolean outputs and any finite nonempty input alphabet, including unary. The second holds for every output alphabet of size at least two. [Both fractional maximality statements](open_questions.lean#L54) hold exactly for singleton outputs. Whether fractional iteration collapses to one fractional stage is a separate question.

```text
two-stage  ⊊  single fractional stage  →  fractional finite stages  ⊊  chunked
locally clocked finite stages  =  chunked  →  uniform local  →  RT-closed
uniform local  →  bounded prefix menus
RT-closed  →  weakly RT-closed
```

* [Trace composition](proofs/advice_theory/compose_trace_rt/) uses triples and staggered clocks. [Finite RT disclosure](proofs/advice_theory/finite_rt_disclosure.lean) recovers two-stage advice from observable information on prefixes. [Finite future variation](proofs/advice_theory/finite_future_variation_iff_free_disclosure.lean) instead allows an unrestricted observation.
* [Fractional stages](proofs/advice_theory/fractional/classes.lean) use a common cut inside a rational band. [The log marker](proofs/advice_theory/fractional/log_marker.lean) proves strictness. [Local packet readout](proofs/advice_theory/local_horizon/) gives a separate construction with domain-relative timing contracts.
* [Fieldwise LT](proofs/advice_theory/fields/prefix.lean) fixes one cut per rational band before choosing any alphabet, machine or runtime. A start bit begins a new field; position zero is implicit. [Folded traces](proofs/advice_theory/fields/trace.lean) restart at each start, with incoming signals from the right taking priority. A [reset scan](proofs/advice_theory/fields/restart.lean) finishes the two-stage preparation. Each field gets its own isolated LT prefix output followed by blanks. A [content-dependent variant](proofs/advice_theory/fields/delimiter.lean) processes the whole piece through the first delimiter at $j$ if $2j<s$ for field length $s$, and emits only blanks otherwise.
* [Interval simulation](proofs/advice_theory/intervals/closure.lean) needs no common length rule. For a job of length $m$ starting at $l$, require $m\le D(n-l-m)+K$ with fixed constants. The [engine](proofs/advice_theory/intervals/engine.lean) masks unrelated lanes and runs asynchronous packed strips, even for adjacent jobs sharing a packet. The [simulation](proofs/advice_theory/intervals/simulation.lean) preserves the isolated changing exterior. Each packet fires once all its lanes are ready. Strongly RT-closed preparations discharge the tags, including under alphabet lifts. [Finite colors](proofs/advice_theory/intervals/colors.lean) allow overlap across colors while retaining every output and the input.
* [Independent schedules](proofs/advice_theory/intervals/schedule.lean) choose the jobs on a control track independent of their data. [One test](proofs/advice_theory/intervals/sharp.lean) characterizes uniform simulation of **all** spatial LT jobs: reverse each job and force the last output bit to one. Constant data recover the boundary flags. Moving a single one near the end of a job forces distinct early outputs; the [local branching bound](proofs/uniform_local/fan.lean) then forces the tail inequality above, regardless of how late the job starts. For semantic strong RT closure the one-test equivalence is proved **assuming** that inequality.
* [Fieldwise reversal](proofs/advice_theory/fields/separation.lean) splits at the first letter different from a fixed letter. On binary input $0^r v$ with $v$ starting in 1, the first field stays zero and the second starts with the reversed selected prefix of $v$. Varying the end of that prefix produces unboundedly many distinct advice prefixes; increasing $r$ places the observation arbitrarily late. This distinguishes a single packet layer from every finite fractional pipeline, without deciding whether fractional iteration collapses.
* [Late-prefix variation](proofs/advice_theory/fractional/late.lean) bounds the number of output prefixes at a fixed sufficiently long input prefix. `Late` compares equal-length words. For the canonical fractional stages the stronger `Near` compares even unequal lengths: a late prefix contains the cut, so the finite code for the endpoint marker also fixes the readout clock.
* The [binary echo](proofs/advice_theory/fractional/strict.lean) breaks even `Late`. Its last two even marks at $2a,2b$ select packets $a\le p<b$. A slow signal from packet $b$ returns via $a$ to certify $n=3+2b+4(b-a)$; otherwise the consumer uses the blank branch. A faster signal samples the left shift at time $2+b+2(b-p)$, reading letter $2+3b-p$. With $b=a+2h$, the prefix through $2b$ reveals $h$ free odd bits beyond it. Increasing $a$ makes the prefix fraction arbitrarily close to one.
* [Uniform programs](proofs/uniform_local/program.lean) have finite control independent of the target. The [pipeline compiler](proofs/uniform_local/pipelines.lean) proves the two inclusions. The [volume bound](proofs/uniform_local/volume.lean) is necessary even for a Boolean endpoint, and [middle markers](proofs/uniform_local/markers.lean) violate it. [Prefix counting](proofs/uniform_local/prefixes.lean) gives a geometric formulation. [Diagonal broadcast](proofs/uniform_local/diagonal.lean) shows why geometry alone cannot imply effective elimination.

### Chunked advice and prefix menus

In [chunked advice](proofs/advice_theory/chunks/collapse.lean), a right-to-left finite-state scan of an RT trace emits a bounded word per position, possibly empty. Concatenate in input order; only the total length must equal the input length. One locally clocked packet layer suffices, even for a composition of many layers.

For a language test alone, the total length can vary. [Inverse homomorphisms preserve RT](proofs/advice_theory/chunks/inverse.lean): given a fixed word $f(a)$ for each letter, test $f(a_1)\cdots f(a_n)$ at the deadline for the original input, even if some or all words are empty. This does not assume closure under **direct** images.

For each input prefix $p$, a [prefix menu](proofs/advice_theory/chunks/menu.lean) consists of at most $K$ words. For **every** continuation $s$, some whole menu entry is a prefix of $A(ps)$ of length at least $|p|-c|s|$. A scan emitting at most $c+1$ letters per position gives one entry per possible incoming state. The empty continuation forces $A(p)$ itself to be present. Thus $K=1$ is causality; $c=0$ is finite future variation. [Successive slopes](proofs/advice_theory/chunks/sharp.lean) are strictly different even over bits.

* **No effectiveness assumption.** [Linking](proofs/advice_theory/chunks/linked.lean) replaces independent menus by a fixed number of slots. Each new entry extends a previous entry by at most $c+1$ letters, without increasing the slope. For positive slope, [primitive recursive updates](proofs/advice_theory/chunks/effective_links.lean) suffice for strongly RT-closed advice: longer suffixes can use the empty entry.
* **One comparison language.** A [test on two marked positions](proofs/advice_theory/chunks/pairs.lean) partitions each prefix into a bounded number of classes. For each $w$, split $A(w)$ into $|w|$ pieces of length at most $c+1$, allowing empty pieces. One split must work for **all** prefixes of $w$: positions in the same class must get equal pieces. With an unrestricted test this is exactly a plain menu of slope $c$. With an RT test and strong RT closure it is exactly chunked advice of width at most $c+1$. The [decoder](proofs/advice_theory/chunks/pair_reader.lean) needs neither persistent class names nor a supplied split.
* **Other exact criteria.** Under strong RT closure one can instead require RT [short edit equalities](proofs/advice_theory/chunks/edits.lean), [nondeterministic lists](proofs/advice_theory/chunks/lists.lean) with a bounded set of answers in one successful slot, or [boundedly many prefix-closed annotations](proofs/advice_theory/chunks/images.lean) whose projections after RT tests are RT. The [graph test](proofs/advice_theory/chunks/guesses.lean) selects the answer. A [cut criterion](proofs/advice_theory/chunks/cuts.lean) separates incompatible updates only where they are actually used.
* **Open converse.** Does strong RT closure plus a [plain menu](open_questions.lean#L173) suffice? Equivalently, can some RT comparison replace the unrestricted one, possibly at a larger width? A positive answer would also prove that uniform simulation implies chunked advice. The [binary reduction](proofs/advice_theory/chunks/factor.lean) shows why even two predictions at zero slack matter: obtaining a spatial LT producer in that case would give one for every strongly RT-closed advice. [Separation of disjoint letter images](proofs/advice_theory/chunks/converse.lean) suffices for the converse, but that hypothesis itself implies RT = LT.
* **Bounded witnesses.** For an RT language $L$ and letter map $\pi$, suppose each word has at most $K$ preimages in $L$. [Closure under these projections](proofs/advice_theory/chunks/bounded_images.lean) already implies RT = LT for $K=1$. The unique-witness case gives every fixed bound: discard a candidate if there is a smaller witness, a test with one fewer possible witness. **Assuming** the plain converse just for binary advice with two predictions at zero slack, binary RT = LT also implies this projection closure. A suffix supplies a certificate; enough padding forces a chunk prediction to include it in full. Under collapse, the [full conjecture](open_questions.lean#L239) is therefore equivalent to its version with an RT graph test in place of strong RT closure.

### Programming advice with the length

On input `0^r 1 …`, the number $r$ encodes a program and its input. More suffix cells give more computation time. The following are **limits as the available length grows**, not algorithms deciding uncomputable predicates on a single finite input.

* [One-shot computation](proofs/advice_theory/fuel/characterization.lean) marks offset $y$ after the delimiter only for a correct result and eventually marks every defined answer. The possible partial functions are exactly the partial computable ones. The [universal marker](proofs/advice_theory/fuel/diagonal.lean) allows at most two outputs on any fixed prefix but has no computable finite disclosure probe, refuting the proposed upgrade from free to RT disclosure.
* The [revisable tape](proofs/advice_theory/fuel/tape.lean) writes repeatedly to indexed positions. It realizes exactly [limit-computable matrices](proofs/advice_theory/fuel/limit.lean): each bit has computable guesses that eventually stabilize, with no required convergence rate. The upper bound for this header protocol uses only weak closure. [Graph evaluation](proofs/advice_theory/fuel/graph.lean) also lets the tape reproduce any strongly RT-closed binary advice with unary input encoding and enough padding, not necessarily at the original length.
* [Recurrence](proofs/advice_theory/fuel/recurrence.lean) finds one header for which every finite pattern appears at arbitrarily late blocks of suffix lengths, uniformly over suffix contents. The block size may be any computable function fixed before choosing the header. [Binary batching](proofs/advice_theory/fuel/batch.lean) parses arbitrarily many jobs with no extra track. [Moving just one `1`](proofs/advice_theory/fuel/separation.lean) varies the fuel and lets a trailing field absorb the difference. At one fixed length all $2^k$ patterns appear in the last $k$ advice bits of a shared input prefix, as close to the end as desired.
* [Length alone](proofs/advice_theory/fuel/dyadic.lean) suffices. Write $n=P+s$ with $P$ the largest power of two at most $n$. A backward scan places the recurrent header just before $P$. Changing $s$ selects [any finite pattern](proofs/advice_theory/fuel/lengths.lean) starting at zero-based position $P$, with the same offsets at every larger scale. This violates `Near` even on unary inputs.
* The growing left field can simultaneously [fill every fixed cell](proofs/advice_theory/fuel/streams.lean) with any prescribed limit-computable stream. Alternatively, one advice serves every limit-computable matrix by encoding program, row and column in the position; unrelated cells need not converge. In the [noncomputable example](proofs/advice_theory/fuel/noncomputable.lean) even selecting one correct sample length per bit is impossible by a computable rule.

## Binary language and conditional algorithms

* **Complete language:** [compile a reversed argument](proofs/conditional/reversal.lean), [execute it with a fixed reader](proofs/conditional/reader.lean), [encode the reader in binary](proofs/conditional/witness.lean). The [header removal theorem](proofs/conditional/remove.lean) needs the projection to work for every sufficiently large capacity, not just the input length.
* **Common simulation:** On the interpreter's token alphabet, `reverse_of_collapse` gives a stronger operation than ordinary reversal: a recognizer can consult the input **and** its reversal together. At each prefix deadline the [fixed interpreter](proofs/conditional/skew.lean) reads the same program forwards and the newest query backwards. [Batch evaluation and search](proofs/conditional/search.lean) compile this trace into another [array program](proofs/conditional/array.lean). The [multitape bounds](proofs/conditional/multitape.lean) count both writing and running the code.
* **Quantified formulas:** [trace invariant](proofs/conditional/qbfTrace.lean), [program generation](proofs/conditional/qbfCompile.lean), [solver](proofs/conditional/qbfSolver.lean), [hardness implication](proofs/conditional/qbfHardness.lean).
* **Sequential orbits:** [Toeplitz hashing](proofs/conditional/orbitHash.lean), [landmarks](proofs/conditional/orbitLandmarks.lean), [split-state powering](proofs/conditional/orbitPower.lean), [fine](proofs/conditional/orbitFine.lean) and [coarse](proofs/conditional/orbitCoarse.lean) simulations, [clock inequalities](proofs/conditional/orbitClock.lean), [uniform generation](proofs/conditional/orbitGenerator.lean). [frontier.lean](frontier.lean) transfers the exact-width bound to generated systems and distinguishes it from an asymptotic space bound.

## Verification

The [toolchain](../lean-toolchain) and [dependencies](../lake-manifest.json) are pinned. [CI](../.github/workflows/ci.yml) shows how to restore the required dependency caches.

1. [Model](Model.lean) imports Frontier, not our proof library. The 16 intentional `sorry` placeholders in [Challenge](Challenge.lean) are comparator inputs only.
2. Run `lake build` at the repository root. [Solution](Solution.lean) proves the claims without importing the challenge. The [root audit](../CellularAutomata.lean) rejects an imported challenge and checks all project modules in the proof closure, including the catalog and open questions.
3. In a trusted built checkout, run `bash scripts/exports.sh` followed by `lake env leanchecker --silent --from-export build/Solution.ndjson` to replay the kernel.
4. For an independent comparison, run `lake comparator` on Linux with working `bubblewrap` namespaces in a clean checkout without a pre-existing Lake build directory. This builds both inputs in isolation and compares the [configured targets](../comparator.json).
