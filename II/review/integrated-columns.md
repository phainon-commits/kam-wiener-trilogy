# Integrated review of Paper II

Astra, 25 December 2026, Singapore. First directory read at 17:07:21. Reviewed recovery.tex and all nine inputs in entry order, including the arithmetic examples and the finite evaluation and continuity arguments. The main focus was lifts.tex, uniform.tex, packets.tex and arithmetic.tex. The review concerns mathematics and consistency of claims. It does not revalidate bibliographic priority or the PDF build.

**Verdict.** The leading column law, projected law, arithmetic sandwich, class criterion and fixed-rotation proof are consistent with one another. I recommend clarifying the dependence of constants below before circulation. I found no defect in the core column estimates. The target is the horizontal periodic displacement, with recovery of the vertical component by a bounded difference. There is no claim of an identical minimax value for a different norm on the two-coordinate graph.

## One substantive quantifier clarification

The general convention at introduction.tex 33–36 allows comparison constants to depend on $\gamma,\tau,r,s$. For the **sufficiency direction of the fixed-rotation test** (tests.tex 75–158) the constant in the resulting linear-law comparison must also be allowed to depend on the finite value of the test for that particular rotation, or simply on the rotation. The proof at tests.tex 125–140 uses this dependence. The earlier uniform estimates and the positive class theorem do retain their advertised uniformity.

A negative control for a class-uniform reading is $\tau=2$, $r=A=5$. For each arbitrarily large denominator $P$ in a string of ones insert a single digit $P$, giving $Q\asymp P^2$, then continue with ones forever. All these rotations share a common type bound. Each passes the fixed-rotation criterion, since only one jump is exceptional. Yet $k$ nearest $P^{3/2}$ gives $G_A(k)\asymp P^{-9/2}$, $S_P^*\asymp P^{-6}$, $D_P\asymp P$. At $t=P^{-1/4}$ the lower bound from the observed frequency $P$ gives $J_N(t)/(t\rho)\gtrsim P^{1/8}$. Thus no common constant for the linear law follows from just finiteness across this family.

Suggested sentence for the fixed-rotation section: “In the conclusion of the fixed-rotation test the comparison constants may also depend on the rotation number.” This leaves the radius threshold for the underlying response unchanged.

## Scope clarifications

* In Proposition on real prefixes (lifts.tex 162–171), attach “at a trigonometric polynomial force” explicitly to the derivative statement, and take $L\ge1$. Its proof uses a finite base force as well as a finite direction. The introductory definition already limits the variation to this setting. “Starting at a fixed real polynomial solution” would be clearer as “Starting at the analytic lift of a fixed real trigonometric polynomial force.” The lift itself need not be a polynomial.
* In introduction.tex 41 state that $N$ is a nonnegative integer. The exact linear tail uses $k=N+1$ as the first unobserved integer. If fractional cutoffs were admitted this equality would fail. In the definition of the projected sum use integer $L$ as in the preceding theorem.
* The carrier cutoff in the uniform theorem preserves the inequalities after adjustment of the error constant. It need not leave the supremum exactly unchanged. This distinction is already used correctly in effective.tex 38–43. Adding “in these inequalities, with a possible change in C” would prevent an exact-equality reading.
* The restricted-observation variant concerns sets of allowed data containing zero, with the entire hidden tail still free. The order comparison to a projected sum is proved for observations supported on at most $m\ge1$ positive indices. It uses the availability of the baseline tests at 1 and $P$ when needed. It should not be extended verbatim to every allowed-data subset. The current statements preserve this distinction.

## Checks through the proof

### Lifts and normalization

The two nonzero difference inverses have product multiplier $-d_i^{-2}$. Expansion gives the defect correction $h'E'w$ with the displayed positive sign. The compatibility condition for the Newton source is exact by symmetry of the difference in the bilinear integral and a primitive of the zero-mean kick. For the physical variation use the primitive of its polynomial direction. Both scalar corrections are present. The first removes the mean for the second inverse, and the last makes the displacement variation mean zero.

The mean of the new lift in the inverse change needs no further translation. In the differentiated Fourier integral the inverse Jacobian cancels the substitution factor. On the zero mode this leaves the constant derivative $\langle h'w\rangle=0$. For complex parameters the contour can indeed be deformed inside the available strip. The displacement projection in the finite algorithm also preserves the mean because its weighted subtraction is done after the first projection and before differentiation.

In the edge argument the second-order error is bounded by the quadratic defect estimate times a bounded scaled defect. The refined prefix estimate can be used on the displacement and its derivative independently of the coarse convergence argument. Summing actual shell masses closes the slope bound at $r=2\tau+1$ and the output convergence at $s=r-2\tau$, including partial final shells. Contact propagation identifies the same lift for different real paths.

### Uniform leading term

The prefix and crossed scales in uniform.tex 8–39 use both the hidden denominator $Q$ and the first eligible multiple of $P$, even when $P\ge k$. The inverse cost has polynomial growth of degree at most $A$ because $A\ge2\tau$. The comparison through the low scale pays $t Q^2 k^{1-A}\epsilon+t\rho X\epsilon=O(t\rho)$. For a single added pair the two regimes in the fourth power of the inverse cost give $O(|b|\rho)$ even at equality in the regularity assumptions. Opposite signs use identical data and the same remaining budget. If the budget is exhausted the lower bound is vacuous, as required.

The normalized cosine has coefficients of modulus $L^{-r}/2$ at each sign. The high-column reduction first discards the off-band tails of each signed exponential, which costs $O(t\rho)$ by the differentiated identity and the prefix estimate. Only then are the conjugate bands disjoint, so the two half weights add to one independently of phase. The two scalar terms cost $O(t)$ times the uncorrected column bound via the zero means of the two primitives.

When a large column improves the tail, the anchor follows by an $\ell^2$ bound on the remaining weights. The translated separation proof excludes the anchor before estimating the other rows. The outer annuli sum since $A>1$. The anchor factor is at most $\rho(i_0/L)^r$ because it is in the hidden range. If $\xi>\sqrt t$ then $L/X<t^{-1/(2A)}$, so $\delta^2\lesssim t^{2-1/A}\le t$ and $\xi\delta\lesssim t$. The one-sided unit-character estimate therefore works without a uniform smallness assertion for all hidden phases. Integrating against the actual masses, with one common $G$, retains $b_t(G)$ and absorbs the fallback value by the zero observation. Taking a supremum does not require attainment.

### Packets, arithmetic and the projection

The two derivative budgets in packets.tex 23–44 follow with observed dyadic endpoints up to $2L$. The multiscale bound survives that factor of two. Periodization on a single piece yields coefficients $M\widehat v(nM)$ and a weighted square sum $O(\ell/M)$ for the unscaled coefficients. This gives $O(1/M)$ per piece. The proof also applies to the rescaled phase with no linear winding.

On the two central bands the rational residue weight is two-sided on residue zero. It has square sum $O(P^2)$ away from zero. Each fixed shift permutes residues, and terms containing at least one nonzero residue cost $O(PD_*)$ after the split. The zero-to-zero multiplier perturbation uses only $S_L$. Outside the inner band, the contour shift is valid for either sign of $L-i$ because $\Re\psi'\ge1/2$. Two integrations by parts cost $O(P^2/L^2)$ after the exponential. Long shifts, the inner scalar and the final multiplication admit a common spare strip for the weight $s$. For the complex column the cosine and sine are the real and imaginary parts of the complexified linear equation. At least one has half the complex norm by the triangle inequality, with no assumption of disjoint signed supports in this step.

The singleton in arithmetic.tex is a genuine force harmonic. The relative first-correction remainder keeps $d_q^{-2}$, and after rescaling the inverse phase has a fixed arc of nonvanishing curvature relative to its amplitude. A vanishing observed amplitude only enters the upper bound. The localized Fourier lower bound is for an absolute sum, so no assertion of pointwise noncancellation is needed. In the reversed coefficient integral the sign of $(i-L)/q$ is correct. The restricted tail $|i-L|\le i/30$ lies inside the chosen carrier and output bands. Every contributing carrier is divisible by $\gcd(q,P)$, so averaging uses at most $O(k/\gcd(q,P))$ possibilities. This also produces the required projected lower bound with budget fraction one half.

Reduction of $C_1$ to convergents is used only inside the maximum with the linear term, essential at $3\le r<4$. The fixed-frequency estimate still uses the true divisor. The mixed residue interpolation uses $1/A\le\zeta$, $\lambda+\zeta\ge2$ and $L\ge P$. Its additive baseline can be absorbed on both sides already at one observed pair. The case $N=0$ needs no such observation because the baseline is then comparable to the linear term. At $L>Q$ the coarse column alone is enough.

### Remaining claims

The class proof chooses a slightly smaller type exponent only for strict failure. This handles $A=2\tau$ while retaining the required type upper bound. The threshold $2+\sqrt{14}$ is the class linear-law threshold. The appearance of $1+\sqrt{17}$ in the proof of the fixed test bounds a parameter region, and the paper does not assert an unproved sharp all-frequency matching result there. The fixed-test proof and the counterexample in tests.tex reproduce the required exponents. In the two-radius example the small-radius bound follows directly from comparison with the identity at type five.

The finite algorithm retains all intermediate products until its stated projections. The exact normalization, scaled defect induction, polynomial grid size for fixed support count and endpoint requirement of an additional scalar agree with the claims. It uses exact real arithmetic and makes no bit-complexity promise. Strong continuity and the separate test against uniform continuity at the endpoint are consistent with the loss norm and with a single real column.

## Evidence

At 17:07:54.914–17:07:55.090, an in-memory python -B check found 85 distinct labels, 165 resolved references and 11 bibliography keys covering 12 citation uses. It verified 4,680 residue progression cases including the noncontributing residues and 112 synthetic real cosine normalization cases with disjoint conjugate bands and multiple weights. These finite checks do not establish the analytic estimates. A single trailing TeX control space in the main inequality is harmless. Three source files were edited concurrently during the initial read. I rechecked the affected statements and used the following SHA-256 prefixes from the check.

| File | Prefix |
|---|---|
| recovery.tex | e2abd56872c4 |
| introduction.tex | 9811fecfdf1a |
| context.tex | 53489ef9d21a |
| lifts.tex | 37ae208f5727 |
| uniform.tex | 5981c6644d12 |
| packets.tex | 218dc4f4c5f2 |
| arithmetic.tex | edffdfef3422 |
| tests.tex | 6abc2c1854d0 |
| effective.tex | 83f9e61999e6 |
| references.tex | 0d6a55cf989f |
At 17:09:23 the entry and nine inputs retained the checked timestamps and sizes. No source edits were made by this reviewer. Review closed at 17:09:27 Singapore time.
