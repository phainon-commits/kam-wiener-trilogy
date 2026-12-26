# Paper I · From the marked kernel to the actual error

## Reading the indices

In the coefficient and radius theorems the paper's order is `n+1`. Thus `Envelope.H n (Strip.K ω (r-s)) q` is
\(q^n q^{s-r}d_q^{-2}\). The extra entry at zero is zero. Input and output live in the same real Banach model `Wiener.X`. Applying `Jet.unpack` with the relevant weight recovers their physical Fourier coefficients. The norm of the stored vector is the weighted Wiener norm. Projection keeps both signs of each frequency.

## Coefficient criterion

* `Coeff.Laurent.marked_kernel` gives the two estimates for the same coefficient. The first constant is chosen before the rotation. The second uses the supremum beginning at the largest absolute input frequency. The argument applies to arbitrary repeated frequencies and permits zero partial and total momenta.
* `Shell.Temporal.diagonal_time` evaluates the scalar iteration at the sum of the independent square-zero parameters. Extracting their full product multiplies the degree-j coefficient by j factorial. `Coeff.Laurent.physical_tagged_diagonal` applies this identity to the actual tagged Fourier sum. The reciprocal factorial in `realKernelForm` cancels it. The equality `realKernelForm_extends` is checked for every finitely supported real input.
* `Jet.diagonal_extends` and `Jet.kernel_tail` now apply to one diagonal. Averages over all permutations give symmetric representatives. The two norm errors are suprema over the entire closed unit ball. `Jet.beyond_eq_phi` converts the strict cutoff q greater than N to the inclusive one at N+1.
* For the converse, fix q greater than N. Set j = 2n+3 and p = jq−n. The real test uses the modes ±1 and ±p. A finite interpolation in the amplitude at p extracts the mixed term. The output row jq disappears under the output projection. For the projected input, the degree n+1 pure low-frequency term cannot reach that row. The divisor at jq costs at most j times the divisor at q. `Jet.Extends.lower_tail` consequently gives one test for the full norm and both errors, also at N = 0. Its only assumption about the map is agreement on finite Fourier inputs.
* `Jet.coefficient_iff` and `Jet.bounded_values_iff` give the threshold. `Jet.coefficient` supplies a `RowResult` including both comparisons, uniqueness among all continuous extensions and compactness of the closure of the ball image precisely when H tends to zero. The output projection has finite-dimensional range. Uniform convergence on that image is characterized by `Wiener.compact_image_ball_iff`.
* `Jet.arithmetic_index` extracts the positive optimal Diophantine constant at the required exponent. `Jet.uniform_rows` and `Jet.UniformRows.index_bound` give a rotation-independent upper constant. `Jet.coefficient_sharp` establishes matching lower and upper bounds for the rotations √2/m as m tends to infinity. `Jet.no_smaller_power` rules out every smaller real exponent and any proposed uniform constant.

## Radius and uniform expansion

`Shell.thm_radius` selects symmetric forms at every degree and uses them for a single `Shell.Response`. The nonnegative regularity indices and irrationality are fixed. The only extra existence assumption is in degree one. The response includes a normalized increasing lift with continuous derivative bounded below by 15/16 and uniqueness among continuous normalized solutions. The same response contains the two-sided error estimate at every sufficiently small positive radius, compact-direction convergence and all fractional rates.

In particular the endpoint big-O condition is equivalent to existence of the next bounded coefficient, and the endpoint little-o condition fails. `Shell.thm_peano` quantifies over arbitrary competing polynomials. Its necessity uses `Jet.prop_jet` on finite analytic test directions. For orders at least two, `Shell.thm_peano_higher` needs no extra existence assumption.

The best approximation problem is separate. `Shell.thm_best` allows the competitor to change with the radius and constructs a witness from a dyadically truncated input. `Grid.degree_iff_symmetric` identifies the competitor class with the one using symmetric continuous multilinear forms.
