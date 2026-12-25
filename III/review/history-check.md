# Four-lift history check

Sol reviewed the four-lift reduction in `III/review/cubic-audit.md` against the parameters, flux cancellation and phase calculation in `work/joint-fourier-recovery/paired-mode-followup/full/cubic.tex`, especially §§2–5 of the audit and the old construction through the final projection. This supplementary certificate does not modify either source.

## Running the certificate

Run `python -B check_history.py` from any directory containing the script. Use `--json` to print every rational exponent, threshold, strict margin and finite test count. The script uses only the standard library, reads no source files and writes no files. Leave Python optimization disabled.

Final isolated E-drive replay started at UTC 09:32:18.609 on 2026-12-25 and ended at 09:32:19.187. It took 0.578 s, exited 0 and ran 58 strict power checks, 5,700 integer cells and 45 formal four-character identities. The stdout-format regression was repaired after that first run. The current script SHA-256 is `78d80c0544bbf3eb56bd9eb01ec63f44269b71a996ced088df2fe626d607095e`.

At UTC 09:38:34.183–09:38:35.216, both entry points exited 0 in an E-drive replay. The ordinary output retained its finite-character summary, and Python’s standard json.loads parsed --json stdout as one object with the same 1,140-cell count. The plain output was rejected. Appending the old trailing summary to valid JSON reproduced Extra data at line 350, column 1.

## Exact power checks

All exponents below are in U unless stated otherwise. Comparisons use fractions and the decimals are for inspection.

- The merged cubic and fast switch have a raw second-difference power of −5.0191583452 against the target −5.018, a strict margin of 203/175250. After applying the physical Aʳ weight the same margin separates the force from the budget power −.008. Placing the B mask inside this switch defeats the budget bound.
- The sizes of the two main corrections have exponents −2.6988291726 and −3.3688291726. Their leading second-difference terms both have exponent −4.6938291726, above the target. Both signs matter even though the B correction makes an asymptotically small phase change. After cancellation, their largest residual exponents are −5.0543291726 and −5.3563291726. The remaining outer-lift edge errors, including the square of the fast edge, all lie strictly below the target.
- The changed-argument exponential remainder is controlled with exponent −.0058291726. The two-center cubic comparison and the chart-center drift in the D correction each have a term of exponent −.0046708274. Omitting the small relative factor 1−λ from the cubic instead gives a positive bound in the same units.
- The script checks rounding the cubic coefficient after choosing P to divide L and the two positive stationary-phase scales. It also checks both routes for the last truncation: the original shell bound has power −1.5528707561 in U, and using the Paper II physical upper bound has power −3.4065416548 in P.

One source notation issue was detected during the first replay. The displayed balance arithmetic in the first section of `cubic-audit.md` writes `2(1+.72)−(r+2)α`. The active numerator is (PQ)², whose P power is `2(1+1.72)`. With that correction the displayed value −12943/2500 and the final conclusion agree. The certificate uses the correct numerator. The old audit was left intact.

## Finite controls and limits

Synthetic denominator chains use B in {3, 5, 8, 13}, their coprime predecessors 2, 3, 5 and 8, respectively, five lengths of the word of ones, and H in {2,5}. The code checks the actual fractional cells without assuming the B chart never wraps. The wrapped chart invalidates the unwrapped identity in six probes. Wrong choices of determinant sign, E residue or K₂ are detected. The cubic congruence passes in 1,140 cells with m divisible by three, as well as in the other cells. The character tests verify the formal four-term alternating identity and its vanishing when the switch contributes no change.

The computations do not prove the smooth global extension, the nonlinear absolute-summation bounds, a uniform stationary-phase remainder, or the full physical lower bound. The small integer tests cover congruence identities and expose incorrect variants. They do not instantiate asymptotic scales or solve for a KAM lift.

