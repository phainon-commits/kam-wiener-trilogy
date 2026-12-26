# Real lifts and Newton corrections in Paper I

The Lean namespace is `KAM.I`. Only named statements below have the indicated coverage. In particular, the convergence criteria do not construct the analytic iterates.

## Uniqueness and the equation

* `Lift.lean` defines `LiftSolution ω F h` with the real interval integral of `h x - x` equal to zero. The equation is stated for the degree-one lift itself. The affine part cancels from the centered difference. `LiftSolution.onto` uses integer translates and the intermediate value theorem. `contact` maximizes the periodic function obtained from the order inverse on the compact unit interval.
* `neighbors` propagates equality to both adjacent orbit points. `unique_dense` propagates equality along the generated additive subgroup, then uses a closed equalizer and `shift_zero`. The latter uses the proved integral identity `mean_shift`, including arbitrary real shifts.
* `LiftUnique.lean`, `LiftSolution.unique`, applies Mathlib's density theorem to the pair of real numbers ω and 1. It assumes irrationality of ω and strict increase of the reference solution only. The other solution is any continuous normalized degree-one lift solving the equation. No differentiability or monotonicity of that competitor, nor regularity of the common force, is required.

## Existence criteria

* `LiftLimit.lean`, `existence_of_shells`, takes a sequence of exact normalized lifts for forces converging uniformly to a continuous force. The assumed bounds are a summable sequence dominating consecutive increments and one positive lower bound on secant slopes for all lifts. It produces a strictly increasing normalized solution and uniform convergence on the whole line. The proof establishes uniform convergence by telescoping and the summable majorant theorem. It passes the integral to the limit by a direct norm estimate and treats the composition of the varying forces with varying lifts explicitly.
* `FluxNewton.lean`, `Flux.weighted_defects`, starts from the numerical majorant recurrence
  `0 ≤ X (n+1) ≤ C R^n (X n)^2`, `R ≥ 1`, `C ≥ 0`, and `C R X 0 ≤ 1/2`. For any nonnegative v it proves summability of `v^n X n` and bounds the sum by `X 0` times a convergent series depending only on v. Taking `X n` to be a strip defect allows C to include the initial width scaling.
* `FluxLimit.lean`, `Flux.newton_limit`, assumes normalized continuous degree-one iterates with real defects bounded by X and increments bounded by `A v^n X n`. For continuous F the output is a real normalized solution, uniform convergence, and an explicit uniform estimate of displacement from the initial lift. This result alone does not enforce monotonicity. The secant lower bound is used separately in `existence_of_shells`.

## One step

* `Flux.lean`, `Flux.balance_of_differences`, starts from solutions to the two individual scalar first-order differences with nonzero slope, a free flux constant and an arbitrary final constant shift. It proves the weighted balance after dividing out the central slope. `Flux.delta_eq` and `Flux.cancellation` use the inverse equation and that balance. The latter is an exact identity over a field, with the same factor `1-b` on both neighbor corrections. There is no derivative of F. In a strip application this algebra is local to a point and its two neighbors where the equations make sense.
* `FluxReal.lean`, `Flux.compatible`, proves the zero mean of the weighted defect for any continuously differentiable real degree-one lift and continuous force supplied with a periodic primitive. With `D(x)=h(x)-h(x-ω)`, `g(x)=h′(x)(h(x+ω)-h(x))`, the proof writes the weighted defect as the backward difference of g minus the derivative of `D²/2 + V(h)`. It uses the fundamental theorem of calculus and the proved shift identity.
* `LiftInverse.lean`, `inverse_change`, constructs the inverse of `id-w` on the real line as an order isomorphism given a continuous periodic w with Lipschitz constant at most 1/2. It proves the degree-one property and the Lipschitz bound 2 on the inverse. `center_lift` centers any continuous degree-one lift by the exact mean of its displacement.
* `FluxBound.lean`, `Flux.delta_bound`, uses the inverse equation and Lipschitz bound for w to estimate the neighbor error by twice the corresponding difference of w. `Flux.defect_bound` turns the cancellation identity into an estimate in a normed field. It assumes separate size bounds on the slope coefficients, linearization parameter, defect and the four Taylor errors.
* `FluxMeans.lean`, `Flux.compatible_of_mean_zero`, constructs the primitive from continuity, periodicity and the actual zero integral of the force. `Flux.correct_mean` proves the integral for the second inversion has zero mean after subtracting the explicit weighted constant. The denominator is proved positive for positive continuous A, in particular for the product of consecutive strictly positive slopes.
* `FluxStep.lean`, `Flux.real_step`, combines inverse construction, neighbor estimates, the cancellation formula and recentering. For a normalized real lift of Lipschitz constant at most 2, the displacement bound is 6 times the sup bound on w. Given the solved balance and pointwise Taylor bounds U and V, the residual bound is `2 (B e + 2 M U) + 2 V`, where B bounds the common linearization parameter and M bounds the slope coefficients. In the Taylor control for w the slope is evaluated at the central point, not at the shifted point. Consequently U must include the product of the difference of slopes and the neighbor displacement.

## Analytic construction

The following independent construction uses actual Fourier coefficients on
the integers and the weight exp(2πρ|k|). The bounds are for absolutely
summable weighted coefficients. The norm is only interpreted on this domain.

* StripWeight through StripFixed and StripDerivative give the algebra, derivative
  loss, analytic composition, and inverse by contraction on weighted complex
  ℓ¹. StripOrthogonal and StripParseval prove the two horizontal line estimate.
  SmallInverse supplies the arithmetic cost used by NewtonExact.standard_bounds.
* StripReciprocal and StripFlux invert the actual Jacobi slope product.
  The inverse has norm at most 2 and absolute mean at least 1/2.
  NewtonMean proves exact zero obstruction, NewtonFlux solves both differences,
  and NewtonLocal through NewtonUpdate bound the pointwise defect after inversion
  and a complex translation back to mean zero. The temporary inverse has
  unweighted zero mean. The subsequent translation fixes the final gauge.
* NewtonStep.step uses seven equal losses. Given a cost J for each difference,
  it needs 40 J² e ≤ σ, consumes width 7σ, and produces defect at most
  16040 J² e²/σ. The same update obeys displacement at most 120 V² e and
  derivative displacement at most 120 V² e/σ for every admissible V.
  NewtonCosts and NewtonSchedule instantiate the coarse scales.
* NewtonIteration and NewtonSum close the derivative reserve and sum the
  increments. StripLimit controls the actual coefficient and evaluation
  limits. NewtonExact.Setup.solve obtains the equation on the closed limiting
  strip for an entire mean-zero force, with the initial slope reserve and
  small error in Setup and State. Geometric growth of any second set of
  costs is allowed. NewtonReal and NewtonDescent prove reality through this
  construction using Fourier reflection and the actual inverse fixed point.

## Analytic parameters and actual shells

* NewtonHol defines coefficientwise complex differentiability on an open
  parameter domain and uniform strip bounds. NewtonHolCompose proves the
  convolution power, exponential and composition theorems by normally
  convergent series. NewtonHolFixed and NewtonHolReciprocal prove holomorphy
  for both inverse fixed points by uniform Picard approximation.
  NewtonHolFlux, NewtonHolStep and NewtonHolLimit.hol_produced give the
  holomorphic update and exact Newton limit for holomorphic data with
  uniform entire-force control on width 2. The starting error may vary
  with the parameter, even nonholomorphically. The bound on each
  coefficient increment uses the actual shrinking width instead.
* ShellScale takes β = 1/16 and first elementary loss 1/(224 L). ShellSeed
  proves the initial defect by the real-height estimate or a complex norm
  bound. ShellStep adds a band and closes the accumulated slope budget.
  ShellBands uses actual projections, with cut n retaining |i| ≤ 2^n/2.
  ShellBranch simultaneously constructs the real and complex branches.
  The disk radius equals small/2^n for the shell ending at L = 2^n.
  The real interval has radius small. The final multiplier can be complex
  of modulus at most 2. ShellHol permits holomorphic curves of both
  parameters. The results here use the linewise holomorphic formulation.
* ShellRefine proves the additional geometric cost estimate from the
  actual arithmetic TwoMajorant. ShellWiener converts strip to polynomial
  Wiener estimates. ShellConvergence proves convergence in the true
  weighted ℓ¹ space. ShellSummable gives convergence at r − 2τ.
  ShellEquation uses the increasing Fourier prefixes and uniform Fourier
  convergence to pass to the full equation. ShellReal gives the continuous
  derivative, strict monotonicity, and normalization in the real solution
  definition used by LiftUnique.

## Actual branch, derivative and fitting

* See [shells.md](shells.md) for the step and shell correspondence,
  constants and parameter caveat. ShellSmooth proves smoothness of the
  same small real branch for inputs with every polynomial moment.
* JacobiDerivative, JacobiKernel, JacobiInverse, JacobiIdentification
  culminate in Newton.Hol.affine_derivative, which identifies the
  coefficientwise derivative on exact affine parameter families with
  Strip.JacobiResponse. JacobiWave.carrier_physical (namespace Strip)
  proves the frequency identity and shifted-strip energy bounds.
* JacobiWaveShell through JacobiWaveData connect the real and complex
  branches to Fit.DiskData. Regime.disk_power uses bounded H directly.
  Regime.disk_phi takes the single-mode family estimate as the remaining
  input via Shell.packet. JacobiWaveReal proves Regime.closed_ball
  for Shell.actual on the full small ball. The default outside the
  existence set is immaterial to all of these estimates.

ShellPhysical.Regime.packet_available now obtains Shell.packet from
Strip.wave_family without any additional analytic hypothesis. See the
last section of [shells.md](shells.md) for the chart, tail transfer,
rates and precise remaining coefficient sufficiency interface.
