# Lean verification of the KAM Wiener trilogy

**Work in progress.** The Lean job checks only the modules listed in [KAM.lean](KAM.lean).
The three papers and their original reproducibility suite have separate checks.
The [coverage register](COVERAGE.md) indexes 31 statements. See the [handoff](HANDOFF.md) for the build procedure and the distinction between candidate and validated results.

## Selected results and scope

* [Lift](KAM/I/Lift.lean) and [LiftUnique](KAM/I/LiftUnique.lean) prove uniqueness for an irrational rotation. One solution is strictly increasing. The competing continuous, normalized degree-one solution need not be monotone. [LiftLimit](KAM/I/LiftLimit.lean) constructs a solution given a sequence of exact approximants with summable increments and a common lower slope.
* [Cubic](KAM/I/Cubic.lean) expands the mixed triple and factors the centered and odd differences in the phase. [CoeffJacobi](KAM/I/CoeffJacobi.lean), [CoeffLabels](KAM/I/CoeffLabels.lean) and [Flux](KAM/I/Flux.lean) give algebraic identities for the linearized equation, square-zero marking and the inverse change of parameter.
* [CoeffPositive](KAM/I/CoeffPositive.lean) proves common phase and a star lower bound for finite sums of valid trees with positive labels, and restrictions on signed labels. The identification of the full response with the tree sum is a separate obligation.
* [Diff](KAM/I/Diff.lean), [DiffPolynomial](KAM/I/DiffPolynomial.lean), [DiffSeries](KAM/I/DiffSeries.lean) and [GridSteps](KAM/I/GridSteps.lean) give the finite difference identities, cancellation of arbitrary polynomial candidates, a series remainder estimate and grid choices.

* [Envelope](KAM/I/Envelope.lean) proves the exact maximum formula at each radius. [Rates](KAM/I/Rates.lean) proves the big-O and little-o criteria under a two-sided comparison hypothesis, including the obstruction at the endpoint. [GridRadius](KAM/I/GridRadius.lean) gives a conditional assembly theorem. The hypotheses on analytic tests and coefficient estimates must still be supplied.
* [Wiener](KAM/I/Wiener.lean) models a positive weighted coefficient space by a chart on complex ℓ¹ and defines the real zero-mean subspace.

* Paper II includes [optimal recovery with arbitrary reconstructions](KAM/II/Recovery.lean), the conditional [prefix reduction](KAM/II/RecoveryInput.lean) and the [class exponent comparison](KAM/II/ClassThreshold.lean).
* Paper III includes [the eight-domain exponent calculation](KAM/III/LedgerAll.lean). Its inputs use units of 10⁻⁵. The final comparison of reconstruction errors requires additional analytic arguments.

The nonlinear construction, the full all-order kernel estimates and the two-sided response and recovery theorems remain open in Lean. No completion of a paper is claimed.

The [proof notes](proofmap/) record parts of the analytic and algebraic arguments and remaining hypotheses. The verification branch holds candidates during development. A successful run always refers to the exact revision printed by GitHub Actions.

## Reproduce

From this directory, with Elan and Python 3.10+ installed, run the following in Bash.

```bash
export LEAN_NUM_THREADS=2
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 tools/check.py inventory
read -ra modules <<< "$(python3 tools/check.py dependencies)"
lake exe cache get "${modules[@]}"
lake build KAM
lake env python3 tools/check.py test
lake env python3 tools/check.py audit
lake env python3 tools/scope.py --lean
lake env leanchecker -v KAM
```

The toolchain and Mathlib revisions are pinned. Each proof file must occur in the root import list. Warnings fail the build. [Audit.lean](tools/Audit.lean) examines declarations by defining module, including private helpers. It admits only the transitive dependencies `propext`, `Classical.choice` and `Quot.sound` among axioms. Counts include generated declarations. Negative controls run in a temporary directory. The final step replays the project declarations using the bundled Lean kernel.

Checking dependencies and replaying the kernel leave a mathematical task for reviewers. Each Lean statement and every hypothesis must be compared with the corresponding paper.
