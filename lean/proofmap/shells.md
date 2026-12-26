# Paper I, iteration.tex — proof interfaces

All names are relative to KAM.I. The named Lean modules below can be
imported individually. The standard frequency index is an integer.
Strip.Mem ρ and Strip.size ρ use the actual weighted ℓ¹ sum with
weight exp(2πρ|i|). Newton.lift u z is z + Strip.eval u z.
Strip.D means multiplication by 2πi times the mode. Wiener.weight s is
the polynomial weight max(1,|i|)^s. The affine identity is excluded from
the displacement norms.

## lem:step, lines 71–90

* Import NewtonStepTheorem. Newton.one_correction assumes an irrational
  rotation, nonnegative τ, positive γ and Strip.dioph ω τ γ. It chooses
  B > 0 before the input strip, force, lift and error. Newton.Force
  requires zero mean and membership on every strip, which includes the
  finite forces in the lemma. Newton.Approx requires normalized u,
  membership of u and D u, Wiener slope perturbation at most 1/16 and
  defect bounded by e on the open strip. A supremum need not be attained.
* For 0 < σ < ρ ≤ 1 and 280 B e σ^(-(2τ+1)) ≤ 1 the same output U
  is normalized, belongs with its derivative to the target strip and
  satisfies (step-size) with 960 B and (step-defect) with 112280 B.
  The latter even holds on the closed strip. For each TwoMajorant with
  0 ≤ b ≤ a, V,t positive, (improved-step) holds with Newton.fine a.
  The coarse bound comes from Newton.standard_bounds and Strip.sup_inverse,
  the improved bound from Shell.cost_two. Neither inverse estimate is an
  input certificate in one_correction.
* The proof uses seven equal losses in place of the paper's subdivision.
  Newton.source_mean_zero proves exact compatibility for the negative
  product of slope and defect. Newton.solve_balance constructs the Jacobi
  reciprocal in the convolution algebra and pays the scalar adjustment.
  Newton.Trace records the actual two inverses, reciprocal with norm ≤ 2
  and zero coefficient of modulus ≥ 1/2, and Newton.InverseData for the
  inverse composition. The implementation takes the zero-mode-free second
  inverse, then fixes the gauge in the final lift by the exact translation
  recenter(f)(x) = f(x − f₀) − f₀. Changing w by a constant translates
  the domain of the inverse lift. The estimates in Newton.correction are
  proved for this implementation directly, without assuming a centered
  linear response. Newton.Trace.real proves preservation of reality.
* Import NewtonHolStep for Newton.hol_step. On an open subset of ℂ with
  uniform error bound and force bound at width 2, every family of traces
  for coefficientwise holomorphic input is coefficientwise holomorphic.
  The required SingleCost is provided by Newton.standard_bounds. For a
  fixed finite band the extra force bound is locally automatic. ShellHol
  obtains the required bounds explicitly. This is the curve formulation
  of parameter dependence. For joint complex differentiability and the
  finite-band condition, see [the parameter argument](parameters.md).

## prop:shells, lines 214–231

* Import ShellTheorem. Shell.available constructs the Regime from
  Strip.dioph, γ > 0 and 2τ + 1 ≤ r. The constant C thereby fixed determines
  the uniform positive radius Shell.small. Shell.Data is real symmetric,
  mean-free unit input in the polynomial Wiener norm. Shell.from_unit reads
  it in the packed Wiener.X model. With L = level n = 2^n, cut n keeps
  |i| ≤ L/2. Data.cut_zero, Data.split and Data.total cover the initial
  prefix, exact disjoint budget and summability.
* Shell.radius L = 1/(16L) and Shell.delta L = 1/(224L).
  ShellSeed, ShellStep and ShellBranch implement continuation, using
  Newton.Setup.solve for the exact analytic limit after each restart.
  The initial defect is controlled by the real axis and slope in the
  real case, and by the complex displacement on the shrinking disk in
  the other case. Shell.Allowed accepts the whole real interval of radius
  small or the closed complex disk of radius small/L. Thus t₀ = small
  and c₀ = small/2 suffice. Regime.at_level and Regime.last construct
  exact solutions. The last multiplier θ can have modulus ≤ 2.
* Import ShellRates. Shell.incrementAt is last minus branch at the
  preceding prefix. Regime.change_mem gives its zero mean and strip
  membership. Regime.change_strip gives (wl) with (1+1/224) Shell.K.
  Regime.change_poly supplies the coarse polynomial norm, including
  membership. Regime.change_refined gives (wlref) with constant
  Shell.refined a r s, including precisely L^(s+a−r) V (1+(tL)^(-b)).
  All four use the same input and same solution. ShellHol supplies
  Regime.curve, curve_step, disk and theta for holomorphic dependence.
* ShellSummable gives Regime.endpoint and Regime.optimal in actual
  weighted ℓ¹. Shell.real_branch in ShellTheorem identifies the same
  real limit for the coarse weight and every 0 ≤ s ≤ r with bounded K.
  Here s ≤ r also follows from bounded K via K_exponent. The passage
  to the exact equation is Regime.equation. Shell.axis_increasing and
  Shell.axis_solution furnish the normalized real C¹ lift and
  LiftSolution.unique rules out all distinct continuous normalized
  competitors. The additional JacobiWaveReal.Regime.closed_ball
  statement (namespace Shell.Regime) gives the uniform lower bound
  15/16 on the derivative for the solution map actually used for fitting.

## Fitting and fractional rates

* JacobiWaveData delivers the two scales of disk and real-prefix
  estimates. ShellPhysical.Regime.packet_available (in Shell) now
  discharges the packet input from WaveFamily for bounded K. ShellClosed
  gives the linear norm estimate at the origin. The derivative and wave
  chain is detailed in [lift.md](lift.md).
* ShellTail identifies every Fit.Section pointwise with the corresponding
  finite Taylor section whenever the rows extend. ShellRows uses the
  difference of the two exact disks and extracts coefficient j+1 with
  factor (2^i/(2c))^j. In ShellBeyond, for N < 2^i one has
  (2^i)^j φ(2^i) ≤ sup(q>N) q^j K(q). At 2^i ≤ N the two increments for
  x and proj N x agree exactly. The projected shell mass is bounded by
  the same mass of x. Telescoping gives Regime.coefficient_upper for all
  input cutoffs N and all j ≤ n, with one common constant. This proof
  uses the actual shell disks and requires that the row already extend.
  It does not replace the coefficient existence theorem.
* ShellRadius and ShellTransfer use Fit.radius_assembly, GridTests and
  the actual upper and lower row estimates. ShellCorollary records the
  result as Shell.Response. The argument n always denotes degree minus
  one, so H n is q^n K(q), the paper's H of order n+1. The extra
  existence hypothesis is requested only at n = 0. Shell.regime_of_H
  constructs an admissible exponent (r−s−n)/2 at every n ≥ 1.
* ShellActual.actual_radius (namespace Shell) consumes only irrationality,
  r,s nonnegative, the order-one existence qualification, vanishing
  degree zero, and Jet.Extends for the specified continuous multilinear
  representatives. It derives bounded H from JetLower. There are no
  hypotheses on tests, constants of comparison or analytic branches.
* For cor:rates, Response.fraction, vanishing, peano, next and strict
  are the two fractional equivalences and endpoint tests, on the actual
  supremal ball error. ShellFractional additionally reduces the weighted
  divisor condition to positivity of γ at (r−s−n−δ)/2 and identifies the
  corresponding vanishing sequence. Shell.actual_of_rows converts an
  arithmetic hypothesis to a simultaneous family of extensions and the
  bounded-next-row equivalence. Its one extra input ext is precisely
  positive coefficient sufficiency, for every individual degree in the
  given pair of real Wiener spaces. Shell.taylor_unique proves independence
  of multilinear representatives.
* ShellPeano defines HasExpansion using existence of increasing normalized
  solutions and a uniform punctured Peano estimate against all normalized
  solutions. Strict monotonicity and irrationality give uniqueness among
  such solutions. HasExpansion.necessary restricts to the exact analytic
  tests of Jet.prop_jet. Response.expansion proves sufficiency on the
  full ball. Shell.expansion_iff is the criterion following prop:jet for
  degree at least two. It uses the same ext input as actual_of_rows.

## Time substitution in the coefficient proof

The separate ShellRowsJetMode, JetHorner, JetExp, JetTime, JetCompose
and JetIterate files (all with the ShellRows prefix) link two finite
constructions. Shell.Temporal.diagonal_time equates the all-label component
of the finite Picard iteration with n! times the ordinary time coefficient
Jet.formal. It applies to any finite frequency set, including repeated
carrier use through the iteration. Shell.Temporal.top_clock computes
the factorial inductively using the second coordinate of a square-zero
extension. The displacement is assumed to start at order one only in
intermediate substitution lemmas. The time iteration starts from zero
and supplies this property. The multiplier calculation uses
(phase − 1)(1 − inverse phase) = phase + inverse phase − 2 and covers
the zero frequency separately.
