# Paper I arithmetic verification

Run from this folder with Python 3.10 or newer:

    python -B check.py

The entry point can also be called by absolute path from another directory. Keep Python optimization disabled so the assertions run. The four Python files together form the standalone package and require only the standard library. They use stdout and stderr, without creating files or requiring source papers, old project files or network access.

## What the checks cover

| Script | Finite checks and relation to Paper I |
| --- | --- |
| coefficients.py | Replays the direct subset recurrence and the flux-based recurrence with marked inputs from coefficients.tex. In 64 finite-field cases of orders 1–8 it checks 4,016 coefficient identities, including 207 zero-output solvability checks. It encountered 1,586 nonzero intermediate mean corrections. It additionally runs the printed order-three identity for sixteen pairs of a modulus and q, using labels \(q,1,-1\) and both shifted divisors. |
| envelopes.py | Exact rational checks of the centered and antisymmetric shifted-divisor differences under thirteen algebraic perturbations. Forty-eight finite cases check the identity splitting the Taylor envelope at \(tq=1\) and equality of the finite best-polynomial envelope’s maxima over all sampled indices and over convergent denominators. These three rational rotation samples use distance to the nearest integer in place of the chord, for orders 1–4 and frequencies through at most 600. |
| radius.py | Replays the finite diagnostics for radius.tex and examples.tex. It checks 45 diagonal translation/Poisson comparisons, 315 spacing samples, 24 mixed signed Fourier recurrences, and 45 exact finite-difference moments. The translation, spacing and mixed Fourier checks use floating point. |

The negative controls remove the flux mean correction, omit a shifted cubic term, or replace a centered difference by a one-sided expression. They expose, respectively, failed mean compatibility, a changed cubic coefficient and loss of the repeated-divisor cancellation. The two error profiles differ by a factor 64 in a finite high-frequency envelope control. In the radius replay, a single prescribed shift captures only about \(8.97\cdot10^{-6}\) of the translation modulus for the near-resonant example.

The formal recurrence and radius diagnostic are adapted from the previously reviewed project scripts. The exact cubic and envelope checks supplement those replays. These calculations do not prove the nonlinear KAM construction, estimates for all real rotations and frequencies, or the two-sided minimax theorem. The Newton one-step and nonlinear continuation diagnostics from the historical replay are outside this arithmetic package.

## Replay record

Sol implemented and executed the isolated package. Astra handles final review. The first run failed on an undersized trial bound for the centered ratio. The ratio tends to 26 in the chosen algebraic test, so the check now verifies a near-limit enclosure as well as a uniform bound across the thirteen samples. The final copy-only replay used Python 3.12 from a different current directory and ran on E: from 2026-12-25 09:52:48.755 UTC to 09:52:57.194 UTC. It exited 0 after 8.438 s. All intended negative controls discriminated. Python 3.10 compatibility follows from the standard-library APIs and syntax used. The executable replay used Python 3.12.

