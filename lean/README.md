# Lean verification of the KAM Wiener trilogy

The [coverage register](COVERAGE.md) maps the 31 theorem, proposition, lemma and corollary environments in the English manuscripts to Lean declarations. It also links to the surrounding sections. The proofs use Lean 4.33.1 and a pinned revision of Mathlib.

For the validation state of a particular revision, match its commit ID to the [Lean workflow](https://github.com/phainon-commits/kam-wiener-trilogy/actions/workflows/lean.yml). The [handoff](HANDOFF.md) explains the checks and their scope. The manuscript reproduction workflow runs separately.

## Verification branch

The correspondence review is in progress. The branch builds all proof modules, checks the transitive axioms, verifies the [candidate theorem names](proofmap/candidates.json) together with the register and replays the Lean kernel. [Grouped diagnostics](tools/branch.py) run separately to locate downstream errors. They produce no artifacts for the Lake build. The main branch additionally requires a complete register.

## Reading the proofs

| Paper | Main questions | Lean entry points |
|---|---|---|
| I | Which derivatives exist, and how small is the error at a fixed radius? | [Marked coefficients](KAM/I/FormalCoeffPhysical.lean), [threshold and sharpness](KAM/I/CoefficientTheorem.lean), [Taylor error](KAM/I/PaperOne.lean), [best approximation](KAM/I/FitTheorem.lean) |
| II | How accurately can one reconstruct a lift from a Fourier prefix? | [Leading term](KAM/II/UniformTheorem.lean), [one progression](KAM/II/ArithmeticCommon.lean), [arithmetic bounds](KAM/II/ArithmeticTheorem.lean), [fixed rotation](KAM/II/ArithmeticFixed.lean), [class threshold](KAM/II/ClassTheorem.lean), [finite evaluation](KAM/II/EffectiveRun.lean), [continuity](KAM/II/Continuity.lean) |
| III | Which frequencies determine the nonlinear gain for paired jumps? | [Central projection and all cutoffs](KAM/III/PaperCentral.lean), [transition and leading constants](KAM/III/PaperCluster.lean), [two histories](KAM/III/PaperCubic.lean) |

The [proof map](proofmap/) explains differences in notation and the organization of the proofs. For the third paper, start with [the progression bound](proofmap/central-iii.md), [the leading constant](proofmap/transition-iii.md) or [the two subsequences](proofmap/histories-iii.md). To review a statement, follow the TeX link in the register and inspect all the named declarations together. Some statements split into several theorem declarations. The two-history result binds the arithmetic data and both risk estimates to a single irrational rotation.

## Reproduce

From this directory in a full checkout, with Elan and Python 3.10 or later installed, run these commands in Bash on Linux.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=2
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 tools/check.py inventory
read -ra modules <<< "$(python3 tools/check.py dependencies)"
lake exe cache get "${modules[@]}"
lake build KAM
lake env python3 tools/check.py test
lake env python3 tools/check.py audit
python3 tools/scope.py
lake env python3 tools/branch.py names
ulimit -s 262144
checker="$(lean --print-prefix)/src/lean/LeanChecker.lean"
test -f "$checker"
lake env lean -s262144 --run "$checker" -v KAM | python3 tools/check.py replay
```

[KAM.lean](KAM.lean) imports every proof file. The build treats warnings as errors. [Audit.lean](tools/Audit.lean) checks declarations by their defining module, including private helpers. The permitted transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The checker in the last command comes from the pinned Lean distribution. The larger stack accommodates the rational certificates. The last pipeline checks both the return status and the exact module list, including the empty root.

The checks establish the validity of the compiled statements in the specified environment. Comparing their hypotheses, definitions and quantifiers with the mathematics in the papers remains a separate review task. The source index includes prose sections for context. Its presence makes no claim of formal verification for every sentence or displayed calculation.
