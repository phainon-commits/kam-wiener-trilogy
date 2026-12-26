# Reviewing a cloud verification run

Open [Lean proofs](https://github.com/phainon-commits/kam-wiener-trilogy/actions/workflows/lean.yml) and select the push with the same commit ID as the checkout. Keep the run URL, attempt number, commit ID and conclusion together. An earlier successful run covers only its own tree.

## Required checks

1. [The inventory](tools/check.py) compares the proof files under `KAM/` with the imports of [the root module](KAM.lean), checks the allowed imports and rejects forbidden source tokens.
2. Lake builds the individual modules with warnings treated as errors. For a failure, identify the earliest failing file and line. A downstream dependency failure may have the same cause.
3. Negative controls exercise a prohibited axiom in source, an imported extra axiom, and an invalid equality proof. The test directory is isolated from the project files.
4. [The audit](tools/Audit.lean) checks every declaration by its defining module. The log must cover every project module and the root. Its declaration count includes compiler-generated auxiliaries.
5. [The correspondence check](tools/scope.py) reads the English TeX inputs, matches their 31 statement environments to [the register](proofmap/status.json), rejects stale documentation and checks the registered names. The review branch also checks [proposed names](proofmap/candidates.json) for every unfinished row. The final release requires every row to be complete.
6. The Lean distribution's own checker replays the project modules with the kernel. The last pipeline fails on a nonzero checker exit, missing module, unexpected module or duplicate replay. The inventory includes the root even though it only contains imports.

## Evidence to retain

Record the conclusion of each step, including any skipped or cancelled step. A partial replay cannot certify the full inventory. The independent manuscript build and numerical scripts have their own results. See [the local reproduction commands](README.md#reproduce) and [the paper correspondence](COVERAGE.md).

For the upper transition bound in the third paper, see [the proof guide](proofmap/transition-iii.md). It identifies the small change of cutoffs used in Lean and the normalization of the observation budget.
