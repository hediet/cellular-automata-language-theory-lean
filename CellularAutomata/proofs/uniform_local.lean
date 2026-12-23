import CellularAutomata.proofs.uniform_local.expressions
import CellularAutomata.proofs.uniform_local.program
import CellularAutomata.proofs.uniform_local.correctness
import CellularAutomata.proofs.uniform_local.composition
import CellularAutomata.proofs.uniform_local.examples
import CellularAutomata.proofs.uniform_local.pipelines
import CellularAutomata.proofs.uniform_local.branching
import CellularAutomata.proofs.uniform_local.bursts
import CellularAutomata.proofs.uniform_local.diagonal
import CellularAutomata.proofs.uniform_local.hardness
import CellularAutomata.proofs.uniform_local.moving.cover
import CellularAutomata.proofs.uniform_local.unit.extract
import CellularAutomata.proofs.uniform_local.pace.extract
import CellularAutomata.proofs.uniform_local.pace.aliases
import CellularAutomata.proofs.uniform_local.pace.quorum
import CellularAutomata.proofs.uniform_local.pace.guarded
import CellularAutomata.proofs.uniform_local.pace.punctual
import CellularAutomata.proofs.uniform_local.pace.band
import CellularAutomata.proofs.uniform_local.pace.ballot
import CellularAutomata.proofs.uniform_local.packing.discards
import CellularAutomata.proofs.uniform_local.unlifted.archive

/-!
# Uniform opaque-state local simulation

`UniformLocal.Program` is a finite program parameterized by a target CA.
`Program.compile` interprets it as a radius-one CA transformer. Primitive
wrappers have finite control and a fixed number of target-state registers.
Expressions can copy states, embed input symbols, apply the target transition,
and observe target outputs. They cannot enumerate, compare, pattern-match,
or otherwise inspect the target's internal state representation.

Programs admit static composition: an outer wrapper targets the entire inner
compiled CA. This remains a local CA, not a scheduled sequence of computations.
The syntax permits finite nesting. `Program.flatten` supplies a single
primitive rule up to a state homomorphism for each target.

`CellAutomaton.IsUniformlyLocal f` asserts that one such program implements
`f` for every target. Endpoint correctness is an independent predicate,
`PreservesRtEndpointOn`. Both implementation and correctness compose.

`Advice.IsUniformlyLocallySimulatable` requires one program per alphabet lift
and output alphabet, chosen before the target CA. Its target receives both
input and advice, matching advised recognition. It has no empty-word endpoint
obligation and makes no time-zero or whole-diagram decoding assertion.

`pipelines` gives actual programs for scans, CART, two-stage advice, and
both finite-stage hierarchies. They compose and zip, and yield strong RT
closure and state-space naturality. With bounded anticipation even weak
semantic closure suffices for uniform simulation.

`Program.volume_bound` limits the number of distinct free subterms across
any finite batch. Bounded distortion is equivalent to linear expansion of
prefix trees. `StableExpansion` tests this after all input-retaining lifts;
it is necessary but not sufficient. `stable_marker_iff` gives an exact
interval test for single length markers. `StableExpansion.local_fan`
bounds how far back a varying suffix can force many distinct prefixes,
independently of the common stem's length. Even on unary inputs, exact middle
and asymptotically accurate interior rational markers cannot be simulated.
This is not semantic nonclosure: `hardness` identifies the missing step.

`pace` compares general compilers with chunked advice. They give exact
prefix readings (`archive_fixed_slope`), not necessarily at the same
time as the input cut. A single synchronized transcript together with an
RT graph test is equivalent to chunking (`chunked_iff_synchronized`).
`unlifted.archive` shows why coverage of individual prefixes alone does
not suffice. `local_lists` gives a linear total charge for marked readings;
`typical_lists` gives an exponential bound on exceptional words on any
binary subtree, without an extra track. `guarded_lists` covers every
mark using one extra bit track. `punctual` places exact readings on
that kind of lift between the requested length and the cut, inclusive.
`trajectory` controls the cuts of one register history: its emitted
length never leads the input by more than a constant, and each nonempty
past has high copies at a whole interval of physical times.
`band_trajectory` samples these copies on a grid. At a fixed cut,
all short extensions draw the *whole* emitted word of their chosen
histories from one bank of size linear in the allowed lag.
The causal choice of bits is not asserted to be computable in real time.
`Frame.cut` follows a target path through a table: it reaches a register
on the two frames before the cut or its base is evaluated after the cut.
`Ballot.dense` chooses one counter label per prefix and finds linearly
many useful register times for each short nonempty continuation.
`Ballot.of_uniform` selects a bounded prefix menu by counting votes,
without inspecting continuations. This does not time the selection.
`Diagonal.History.chunked_iff_narrow` uses a different criterion:
a bounded number of intact histories per frame, with a late hit and
an RT graph test, suffices. A general compiler gives a tracked hit
but not a known bound on the number of histories.

`Pace.Packing` counts places on actual moving paths, with no lag
hypothesis. `early` gives arbitrary amplification for sufficiently
long suffixes. `confinement` bounds the total weight of labelled
inputs with any high copy outside the final address columns. This is
a counting theorem, not an algorithm recognizing those inputs.
-/
