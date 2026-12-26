# Paper II – the uniform leading term

The entry point is `KAM.II.th_uniform` in `UniformTheorem`. The constants and threshold are chosen before the rotation, the last observed frequency, the subset of observations and the radius. Use the predicate `fun _ => True` for all observations. The only requirement on a restricted set is that it contain zero. The definition of `mainTerm` gives both outer inequalities and the comparison of the two errors. The restricted supremum includes the baseline, with cutoff twice the comparison scale times the stated power of the radius.

## Checking the two estimates

* `WindowGain`, `WindowSmall`, `WindowEps`, `WindowCutoff` and `WindowSingle` give the uniform small-divisor products. `PrefixSum` separates the signs before applying the spacing bound. `PrefixBudget` takes the minimum of the two profiles before applying the strip estimates.
* `ColumnSmall` proves the single hidden cosine and the near-frequency comparison bounds for the actual variation. `ColumnTrajectory` telescopes the lengths using the masses of the individual real pairs. This step works also at zero output weight.
* `ColumnDiagonal` estimates the absolute error of replacing a real column norm by the central mass of the positive exponential. The diagonal factor is the inverse chord squared. Its sign disappears in the norm. The conjugate half contributes the same mass on its own band.
* `CentralAnchor` locates a row with large amplitude and weight whenever the normalized score exceeds one. `CentralShift` controls the other rows through differences of indices. `AbelBound` uses finite partial summation to charge the constant part of a cumulative mass bound just once. The resulting estimates in `CentralPeak` and `CentralDifference` control the other rows and the deficit in the dominant coefficient.
* `PhaseProjection` uses the identity $|(1+c)z-cy|^2=1+c(1+c)|z-y|^2$ for two complex numbers of modulus one. Applying the one-coefficient estimate with $c=\xi^2/t$ gives a one-sided bound on the change of the dominant coefficient when $\xi^2>t$. The formal parameter is $\xi=Q^2/(\rho L^A)$, bounded above by $(X/L)^A$.
* `UniformPhase` through `UniformBounds` discharge both hypotheses of `ColumnBounds` in the original weighted charts. `UniformLimit` also proves that the integer search budget in the finite evaluation theorem suffices, for an explicit positive threshold.

The two-point lower bound applies to every reconstruction. The upper bound follows by real-pair paths followed by passage to the original input. See also [the definitions of the actual risks and continuity results](recovery-ii.md).
