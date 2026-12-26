# Reviewing a cloud verification run

Open [Lean proofs](https://github.com/phainon-commits/kam-wiener-trilogy/actions/workflows/lean.yml) and select the push with the same commit ID as the checkout. Keep the run URL, attempt number, commit ID and conclusion together. An earlier successful run covers only its own tree.

## Required checks

1. [The inventory](tools/check.py) compares the proof files under `KAM/` with the imports of [the root module](KAM.lean), checks the allowed imports and rejects forbidden source tokens.
2. Lake builds the individual modules with warnings treated as errors. For a failure, identify the earliest failing file and line. A downstream dependency failure may have the same cause.
3. Negative controls exercise a prohibited axiom in source, an imported extra axiom, and an invalid equality proof. The test directory is isolated from the project files.
4. [The audit](tools/Audit.lean) checks every declaration by its defining module. The log must cover every project module and the root. Its declaration count includes compiler-generated auxiliaries.
5. [The correspondence check](tools/scope.py) reads the English TeX inputs, matches their 31 statement environments to [the register](proofmap/status.json), rejects stale documentation or incomplete rows and requires every mapped name to resolve to a theorem.
6. The Lean distribution's own checker replays the project modules with the kernel. The last pipeline fails on a nonzero checker exit, missing module, unexpected module or duplicate replay. The inventory includes the root even though it only contains imports.

## Inspect the statements

For this edition, the register has 12 rows for Paper I, 11 for Paper II and 8 for Paper III. Theorem names occur 313 times in these rows. Two names each occur twice, so the correspondence check resolves 311 distinct names. The inventory has 366 proof modules for Paper I, 271 for Paper II and 1,126 for Paper III. Counting the root gives 1,764 modules.

In the step called **Match the papers to the compiled declarations**, search for a full name from the register. A line beginning with `PAPER_TYPE` contains a JSON array with four fields in order.

1. The requested declaration name.
2. The module that defines it.
3. The transitive axioms it uses, separated by commas.
4. Its type, printed by Lean from the compiled environment.

Check the type against the linked TeX and inspect the definitions it uses. Lean's pretty-printer can elide implicit arguments. For a result split across lemmas, also check how the final theorem discharges the hypotheses of the intermediate results. In particular, [the central projection estimate](KAM/III/PaperCentral.lean) includes the finitely many initial pairs, and [the two subsequences](KAM/III/PaperCubic.lean) belong to a single rotation.

On `main` the workflow rebuilds the project without restoring project build products from the review branch. It downloads compiled Mathlib dependencies. LeanChecker replays the declarations of each project module over its imports using the Lean kernel. This test covers the project modules and uses the same kernel as the build.

## Evidence to retain

Record the conclusion of each step, including any skipped or cancelled step. A partial replay cannot certify the full inventory. The independent manuscript build and numerical scripts have their own results. See [the local reproduction commands](README.md#reproduce) and [the paper correspondence](COVERAGE.md).

## Reading Paper III

- The [reconstruction lemma](KAM/II/RecoveryComplex.lean) applies to all three main theorems. The contraction onto the real mean-zero space preserves each achievable uniform error bound. Thus allowing arbitrary complex Wiener outputs gives the same minimax risk. The restriction to one conjugate pair acts only on the observed prefix.
- In [the transition estimate](../III/modular/transition.tex), the paper ends the initial segment at the integer part of $P^{0.8}$. The [Lean proof](proofmap/transition-iii.md) uses $P^{0.98}$ for this intermediate step. Both arguments use the same observed projection and the same final error exponent.
- For the reciprocal integral in [the rational certificate](../III/modular/certificates.tex), the paper sums through power 56. The [Lean bound](KAM/III/ProfileCertificateVEstimate.lean) sums through power 44, charges rounding errors and bounds the omitted geometric tail starting at power 45. The [resulting enclosure](KAM/III/ProfileCertificateActual.lean) has the same endpoints.
