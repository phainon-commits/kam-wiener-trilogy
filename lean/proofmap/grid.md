# Paper I · §§5.2–5.3 — real grids and uniform errors

All names below are in `KAM.I.Grid`. The grid argument uses real normed spaces, including Banach spaces. The hypotheses do not require an approximant to be chosen independently of the radius.

| Source | Main declarations | What is proved |
| --- | --- | --- |
| Diff, DiffPolynomial | `diff_pow_lt`, `diff_pow_eq`, `DegreeLE.mixed_eq_zero`, `mixed_le` | The univariate difference evaluates the matching power as m! h^m and kills lower powers. One transverse shift followed by m differences kills any sum of continuous multilinear diagonals of orders 0 through m. The residual bound is 2^(m+1) times the common error bound on the nodes. |
| DiffSeries | `rect_limit_bound` | Finite rectangular sums split exactly. The terms of lower first degree vanish. Geometric tails and finite-node convergence control the difference after subtracting the leading term. |
| GridSteps, GridLower | `choose_steps`, `mixed_lower`, `uniform_lower` | For inverse radii A q and D min(q,1/t), the steps κ min(t,1/q) and κ t stay inside the ball and absorb the entire tail. The same κ works before choosing the frequency and radius. |
| GridRay, GridBridge | `ray_of_series`, `ray_uniform` | A normalized convergent series with bounded coefficients and nonzero coefficient of order m+1 implies the required one-ray remainder. The spacing t/(m+1) then gives a fixed positive multiple of t^(m+1). |
| GridWeight, GridBridge | `weight_choose`, `weight_small`, `weight_eq_iSup` | The supremum over positive frequencies admits a strict half-maximizer. If its index is at most 2m, the supremum is O(t^m). Zero extension preserves the value. |
| GridBest, GridChoice | `full_lower`, `best_sandwich`, `minimax` | The selected tests give the uniform lower bound for every candidate. The actual infimum of ball suprema satisfies the two-sided estimate once a fit is supplied. The fit also bounds the response and gives the two triangle inequalities and explicit max comparison. |
| GridExtract | `coeff_bound` | The inverse Vandermonde estimate follows instead by taking the top forward difference and iteratively subtracting the top coefficient. The constants depend only on the degree. |
| GridTail | `ray_sub`, `tail_extract`, `tail_sum` | Rescaled differences of homogeneous parts are bounded by the full-ball error between the two polynomials, and their common bound times the number of orders controls that error. |
| GridStar | `star_bound`, `ray_star_nonzero` | The positive tree sum implies the normalized leading bound, or nonvanishing along the low ray, given the precise Fourier identification. |
| GridCut, GridEnvelope | `beyond_le`, `weight_eq_M`, `tail_upper`, `tail_lower`, `radius_compare` | A multiple l with t l L ≥ 1 moves a tail starting strictly above L past 1/t. A one-sided kernel comparison at that multiple suffices. The max comparison uses the exact arithmetic split from `Envelope`. |
| GridRadius | `radius_estimates` | Joint conditional assembly. All constants are fixed before the choice of t, cutoff and approximants. In addition to the best-fit inputs, the argument uses homogeneous coefficient upper bounds past the cutoff and lower witnesses at each high index, plus a kernel comparison at the chosen multiple. |

## Analytic interfaces

* `DegreeLE` uses diagonal evaluations of continuous real multilinear maps in every degree, including constants. No coefficient bound on an arbitrary competitor is used.
* `QuotientData` concerns (F(αa+βb)−F(αa))/β. Its coefficients are for the variables uα, vβ. A bound C K on each coefficient, pointwise convergence of the specified rectangles, and a lower estimate on m! times the norm of coefficient (m,0) are required. The corresponding original response term is (m,1). Only real α ≥ 0 and β > 0 are used. `LargeTests` needs this input only at indices q > 2m passing the strict half test.
* The physical response construction, holomorphic bounds on the bidisk, Cauchy coefficient control, real uniqueness, and identification of the homogeneous expansion with actual Fourier data must be supplied separately. The same applies to the §5.1 fit and its error. The estimates above do not certify that these hypotheses hold for the KAM map.
* The symbols m and n have separate conventions. The best approximation degree is m. When using `Envelope.H` or `Envelope.D`, n counts powers lost, so the Taylor degree is n+1.
