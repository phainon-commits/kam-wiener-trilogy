# Cloud verification handoff

## What to watch

Open the [Lean proofs workflow](https://github.com/phainon-commits/kam-wiener-trilogy/actions/workflows/lean.yml). Select the **main** push for this revision and match its commit to the source under review. The independent manuscript workflow checks the original TeX and arithmetic suite separately.

This revision contains 89 proof modules, with 70 for Paper I, 9 for Paper II and 10 for Paper III. The root [KAM.lean](KAM.lean) imports every module. [Audit.lean](tools/Audit.lean) is a separate checker. This is a candidate for the entire current source inventory. The [last successful 56-module run](https://github.com/phainon-commits/kam-wiener-trilogy/actions/runs/51775659595) applies to commit `78ea775c5a345c423c6d0f65defcc1ec2cae7430` only.

## Read a run

1. Record the commit, branch, run URL and job conclusion. Check whether all proof steps actually ran.
2. The source check compares the file set against the root import list. The build runs with warnings treated as errors. For a failure, locate the first failing module and its earliest source line. Report any files blocked by it separately.
3. The negative controls reject a new axiom and a false proof in a temporary directory. The audit checks transitive axiom dependencies in the built project. A count of declarations includes generated auxiliaries.
4. The correspondence check parses the 32 manuscript modules and resolves the listed theorem names in Lean. The final replay uses the Lean kernel on the project. The expected replay covers the 89 modules and the root.
5. Report a skipped or cancelled check as unverified. A green workflow verifies the current Lean sources. [COVERAGE.md](COVERAGE.md) separately lists unproved paper obligations. The optional command `lake env python3 tools/scope.py --complete` is expected to reject this snapshot while the register contains open or partial rows.

## Remaining mathematical work

* **Paper I** needs the bridge from the actual Jacobi expansion to the marked block estimates, analytic iteration and localization on strips, and instantiation of the real-ball comparison hypotheses.
* **Paper II** needs the analytic hypotheses for the prefix and column arguments, the residue estimates and the continued fraction tests. The class threshold calculation has its own statement.
* **Paper III** targets all eight real domains of the rational exponent ledger. This does not yet give the full sparse-pair asymptotics, the transition constant, or the two histories.

See the [build commands](README.md#reproduce) and the [proof notes](proofmap/). Keep a report of any failing step, exact Lean error and source location before changing the proof.
