# Paper III — independent audit of the moving residue

Astra, 25 December 2026, Singapore. Started 17:16:20. I read the eight TeX files of work/joint-fourier-recovery/paired-mode-followup/fixed-radius, with the closest checks on cell-correlations, rational-selection, rotation-and-variation, signed-cells and exponent-ledger. I also compared the central-window arguments in full/leading-constant.tex and full/lowwindow.tex. I did not audit all of the latter two papers or the optimality construction for the cluster constant.

**Conclusion.** I found no blocking defect in the fixed-radius cell proof. Its exponents have small but strictly positive margins. I recommend retaining the signed average and explicitly identifying where its support is used. The estimates also give a quantitative, uniform upper bound with leading constant one in every bounded-multiple central window, as detailed below. This is an internal mathematical audit. The proposed strengthening needs a separate reader.

## Quantitative conclusion

Write $a=\alpha-3/2$, $\kappa=P^{1/2-a}$, $y=L/k_*$ with $k_*=P^\alpha$, and fix
$$
 b=4\cdot10^{-7},\qquad c=b/2=2\cdot10^{-7}.
$$
For every sufficiently late pair, for real polynomial inputs through $L$ in the fixed small ball, I get
$$
 \sum_{3L/4\le i\le5L/4,\ P\mid i}|\widehat{e(Lh)}(i)|
 \le 1+C(1+y)P^{-c},\qquad P\le L\le L_* .
$$
In particular this is $1+O_Y(P^{-c})$ for $L\le Y k_*$ at fixed $Y$. Over the whole enlarged window, multiplying the additive term by $G(L)$ gives $O(P^{-c}\max(G(L),Q^{2-r}))$ because $G(k_*)\asymp Q^{2-r}$ and $r+2>1$. The unweighted error written above need not be small at $y=P^{.0008}$.

The smooth part supported on non-negligible fast curvature already has a stronger estimate. On $P^{1.505-b}\le L\le L_*$ freeze to $M$ and construct the model as in the source. Start the difference cutoffs at $W_0=P^{-b}$ and telescope to the top. Then
$$
 \sum_{3L/4\le i\le5L/4,\ P\mid i}
 \left|\widehat{\chi_{W_0}(Ux)e(L\widetilde h(x))}(i)\right|
 \lesssim \sqrt y\,P^{-.00004}\log P+P^{-.49}.
$$
Here $\chi_{W_0}$ is the smooth polynomial-based cutoff in cell-correlations.tex 46–49, zero for $|g|\le1.99\kappa W_0$ and one for $|g|\ge3.01\kappa W_0$. No arbitrary sharp spatial indicator is inserted. All projection statements involve absolute Fourier sums of a **weighted oscillatory function**, not Fourier sums restricted according to a pointwise property of a row. A lower bound on the supremum of the curvature alone would not force the entire unweighted column to be small.

### Why the clipped starts work

Use $W=P^{-b}2^j$ up to a large constant times $P^{2e_*}$ and $w=\max(0,\min(2e_*,\log_P W))$. Only $P^{w-b}\le W\lesssim P^w$ is now available. Lower bounds on $\kappa W$ use $a+b$ in place of $a$. In upper bounds on the number of rows one may use $W\lesssim P^w$. In the lag exponent keep $\epsilon_L=\max(0,\log_P(k_*/L))$. The following calculations explain why the existing signed ledger needs no changes.

* $a+b<.01458$, $\epsilon_L\le\alpha-1.505+b<.00958$. Both margins exceed $4.27\cdot10^{-7}$. The exponents $l,l_+$ still bracket $\log_P\Lambda_0$ since $\log_P L+\epsilon_L$ stays in $[\alpha,\alpha+.0008]$. In the first two insertions replace $.505$ in the lower bound on $\log_P\Lambda_0-\mu$ by $.505-b$.
* $\kappa W\ge P^{.4854204273+w}$. The polynomial approximation still costs at most $O(P^{.00193})$ limbs and the local fast derivative exponent is at most $\sigma+.00965-w$. In the reachable-row bound the common block oscillation is harmless because $.00193+a+b<.021$. The additive row count is absorbed even at $y=P^{-2e_*-b}$. The first factor in the Hilbert estimate is at most $C y P^w U^2$. The two far-shift powers retain more than $.0058$ spare beyond the stated decay.
* On near shifts $U|s|\lesssim P^{-.437+\mu-w}$. The first and second insertion exponents are below $-.034$ and $-.104$ even with both losses. In the rational selection the slow chord error after conversion is at most $P^{-.36+.15558+a+b}$, below $P^{-.189}$. For the Taylor error in $B_0$ use the sharper basic jet $\|v'''\|_\infty\lesssim P^{.995}$, rather than inferring the same exponent from the seven-derivative bound. The separation of different small targets still dominates $P^{-.025}$ since $a+b+.00958+.00030<.025$. The lower domain boundary $-.01459+w-2\gamma$ and the count $n_0$ with $.01458$ therefore remain valid. Fixed constants are absorbed by the strict gaps.
* All later exponents depend only on the enlarged domain, which has not changed. In particular the diagonal term $D^{-1}$ is smaller than the target at $d_0=.016$ as well. The second square root yields the claimed layer estimate. Summing the excluded-row terms $O(UB_W\log P/P)$ over logarithmically many scales costs $O(P^{-.49})$.

### The low part and the constant one

For $L\ge P^{1.505-b}$ use $\widetilde h$ and $b_1=1-\chi_{W_0}$. The unweighted freezing and model transfers cost $O(P^{-.0365})+O(L^2P^{-3.18})$ by analytic-columns.tex 451–474 and fast-reduction.tex 435–439. These comparisons use only the upper bound on $L$. The model estimates themselves remain valid under the small lowering of the carrier threshold since the decomposition and the $I_d$ orbit cost only use that upper bound. The smooth weighted high-layer estimate transfers to $h$ as well, if desired. Indeed its derivative in the fast variable is $O(P^{.00193+.00958+b})$, hence Cauchy–Schwarz at a splitting frequency gives Wiener norm $O(P^{.006})$. Multiply the quotient error by this factor and the largest full residue mass before restricting the rows. The weighted model remainder still costs $O(L^2P^{-3.18})$ by its supremum bound. The weighted transfer is unnecessary for the unweighted conclusion.

Let $T=P^{b/4}$, $\ell=T/P$, and average over centers with a smooth nonnegative compactly supported unit-integral window of width $\ell$. On every window meeting the low support,
$$
 \sup|\widetilde h''|\lesssim \kappa P^{-b}+P^{.0484}+1+T P^{-.005},
 \qquad \|b_1'\|_\infty\lesssim P^{.5+.00193+.00958+b}.
$$
The last term in the curvature bound is from $H_0'''$. For $L<P^{1.505-b}$ omit all cutoffs and models and take $b_1=1$, using the true lift with curvature $O(P^{.495})$.

After removing the linear phase at a center the error on the rescaled fixed support has $H^1$ norm at most
$$
 C\left(\ell\|b_1'\|_\infty+L\ell^2\sup |h_{\rm used}''|\right)
 \lesssim (1+y)P^{-b/2}.
$$
For a compactly supported error $r_0$, sampling at $T(m-\beta_c)$ has absolute sum at most $C\|r_0\|_{H^1}$ uniformly for $T\ge1$ and arbitrary real shift $\beta_c$. Apply periodization separately to the modulations of $r_0$ and $r_0'$ so the latter transform supplies the actual shifted frequency. The period $1/T$ cancels the $O(T)$ overlap. Cauchy–Schwarz with the reciprocal squared weights completes the estimate. For the linear window the nearest sample costs at most one since the window is nonnegative of integral one. The other samples cost $O(T^{-2})$, also at a tie. Averaging uses $0\le b_1\le1$. This proves the stated bound. The high-layer term is absorbed since $\sqrt y\le1+y$.


## Adversarial checks of the original proof

1. **Reduction to a single residue and a real observation.** On $[P,Q/2)$ nonmultiples contribute at most $CP^2 k^{-r}$, absorbed by $G(k)$, while the future tail is covered by the delay beginning at $U'$. At $k=Q$ the row $Q$ remains hidden. The true physical prefixes give a common strip at each intermediate carrier. The off-band and scalar estimates in analytic-columns use the two distinct central intervals so the intervening long shift is forced to be of order $L$. Merely replacing the middle reciprocal by one would introduce a fixed multiple of $t_0$ times the worst residue and would not be enough for the fixed-radius result. Retaining shifts preserving the zero residue and charging other shifts the factor $L/Q$ resolves this. Every segment contributes its actual mass, giving the stronger hidden-tail statement. The real lower test uses a high cosine of weighted norm one, with hidden frequency at a row approaching the tail supremum. No attainment of that supremum is required.

2. **Cells and shifts.** For a limb $i$ the vector must use all frequencies $mP$ in its inner product. Restricting rows before forming this product would invalidate the exact comb. The double sum over blocks and limbs is bounded first by Cauchy–Schwarz on reachable rows, after which the square of the unrestricted vector norm is legal. Periodization has coefficient $P$ times the ordinary integral, hence the correlation prefactor is $1/P$. The lag translation is $s\in P^{-1}\mathbb Z-\nu/U$ with this sign. The diagonal $s=0$ pays only the total initial length; the other zero-lag shifts obey the far estimate. In the differentiated-denominator part of integration by parts one uses the total length separately for each grid shift. The term $\tau P^{.5434}$ is absorbed by $P^{.995}|s|$ from the far condition and $\kappa W\lesssim P^{.495}$. The model error is charged before decomposing into limbs.

3. **Rational selection.** The three smooth insertions are differences of nested cutoffs divided by the derivative, with the scalar derivative bounded by $C(\eta+|T|)^{-2}$ after the degree-four approximation. The non-small denominator bound uses multiplicities $D/q$ for a fixed reduced label. Summing its dyadic intervals gives $O(P^{-w-.00012}+DP^{-.189})$ without any uniqueness assertion across all large denominators. This argument needs the common center at a fixed cell and fixed fast coordinate. Dropping a label is independent of the fast coordinate once $s,\nu$ are fixed. The first cutoff gives at most one retained shift at each point by monotonicity in $s$ on a common limb. One must not count it as a single constant shift throughout a limb before the later fraction separation argument.

4. **Small labels and slow intervals.** The reversed continued fraction of $V/U$ has a stretch with denominators reaching at least a constant times $U/Q_-$, well beyond the small reduced denominators. Thus $|j_0/q-P/U|\gtrsim q^{-2}$. The actual chord uses $\delta=\nu/U+\psi(u+s)-\psi(u)$, and $B_0$ is independent of the multiple $\nu/q$. For the approximation by $b_c$ the larger tail exponent is $2(101/602)-.120(3.01)<-.02565$. The collar of width $P^{-.34}$ covers the entire chord because $\mu\le .15558$. Polynomial level tests give disjoint targets at fixed fast coordinate and group. The count is additive over targets before the cuts at block boundaries. In particular a block boundary can be charged to at most one target. The allowance uses the **original** interval, including its rounding term, before shortening according to $\nu$. With the shortened lengths alone the subsequent summation over multiples would not be justified.

5. **Rotation gain.** The shell derivative of $\log A$ is $w'+bw$. Differencing gives $(D_+w)' +(T_\omega b)D_+w+(D_+b)w$. The term carrying two inverses thus has a coefficient controlled by the same scalar differential inequality. For the coarse bound at derivative order zero the powers are $4-r$ and $5-r$, with $S^{5-r}\log(2S)$ uniformly bounded. Actual masses give a finite Gronwall constant. At the refined scales $R\le S\le 2H$ the prefix below $U$ costs $O(S)$ by $S\gg Q_-$ and the ordinary stretch. The power gap $2H/U=O(P^{-.00001})$ permits a fixed arbitrarily large polynomial strip-loss exponent for the rest. If the terminal partial shell uses an endpoint above $H$, explicitly allow $2H$ here. For the fine variation use a difference of two log slopes divided by $\delta$. The error at derivative order one is $O(\eta P^{r_\chi})$. Integration over a tested level strip of the local polynomial costs $O(\eta)$ per monotone piece. This avoids paying a full inverse tolerance in the variation bound.

6. **Return ensemble.** In the exceptional-denominator construction the product $d'd''$ is at most a constant times $P^{.2654}$, including either earlier jump. The large-gap integer multiple of $d'$ has spacing comparable to $S^{-1}$ with a common sign and no wrap because the number of points is $O(P^{m_0})$. In the ordinary case the $4i$ residues leave room for errors of size $1/d''$ at both ends. Transferring to the grid via $p_U/U$ introduces $O(P^{q_1-1.5})=o(1/S)$. The angles have size $O(P^{-v_0})$, so the orbit estimate for $I_d$ applies at both ends. Zero-extension on the integer line and $v_0\ge v_c$ give the support size $O(UH_I)$ independently of the number of shifts. At dyadic separation $\zeta$ the pair fraction is $O(P^{-\zeta})$. Using the shortest separation at all pairs would remove exactly the compensating factor.

7. **Slow derivative and signed sum.** The physical cutoff $R=P^p(\log P)^2$ absorbs the two logarithms even after one derivative since $4-r=-1.01$. The discrepancy between the orbit shift and the cell shift must use the derivative bounds for both the original and truncated slow lifts. The error bounds for the local polynomial $T$ control the derivative of the *difference* of two chord averages. After deleting $|T|>C_0\eta$ and large $|T'|$, the estimates on this difference are valid throughout each component, independently of the individual weights. By the coarse collar the logarithmic derivative $c$ of the logarithmic mean obeys $c=B+o(|B|)$ along the whole segment joining the two grid points. Therefore $\Delta C$ has the sign of $B\theta$ and size comparable to $|B\theta|$. The exact product rule for the derivative of the proxy gives the main term $B c\Delta C$ and three errors of strictly smaller order by the first, third and fifth ledger margins. Monotonicity is thus justified on each entire component. Accuracy of the proxy is needed only on the enlarged joint support; confusing these two domains would leave a gap.

8. **Grid edges and reciprocal loss.** A component is an interval in the physical coordinate before sampling. After each deletion, split the discrete sum also if the continuous interval between two adjacent grid points leaves that component, even if no grid point was deleted. This costs two endpoints per cut, covered by the component count in signed-cells.tex 201–240. Similarly charge continuous excursions from a nonzero weight through the edge of its enlargement to the variation of a larger smooth weight. For the other steps, integrating the derivative in the cell index gives a full unit increment with error $O(P^{-2s_0-.00035})$ since $V_1/U\lesssim P^{-4s_0-.00035}$. Variation of the reciprocal between integer neighborhoods costs $O(1/\varepsilon)$, while the additive step error uses the smaller average reciprocal $O(H_I\log P)$ after normalization. The latter follows by summing over dyadic distances with the integer rounding term. The resulting first square root loses half of the margin $m_0-2s_0=.0001$. The lag average restores the factor $1/q$ at fixed fast coordinate. There is only one original limb at almost every fast coordinate within a layer. This gives the second square root with the stated factor $\sqrt y$.

## What I would make explicit in the paper

* The letter $\eta$ changes meaning between the off-lattice displacement and the fine threshold. Distinguish them when assembling the sections. The overlap argument likewise uses derivatives in three different coordinates. Label $\Phi'(n)$ as continuous interpolation and $G'$ as a physical derivative.
* In the local Taylor proof for the fine insertion, if a Taylor interval intersects the support near a limb end, extend the sign estimate by one grid length, compare slopes there and integrate only on the intersection with the shifted limb. The $z$ variation estimate of $g$ suffices. The multiplication by $\chi$ is smooth. No differentiation of a moving set of retained indices is required.
* State explicitly that for the final arithmetic average the absolute value is outside the sum over cells at each block and limb. Applying a triangle inequality over those cells loses the result.
* For the sharp-constant application the central estimate only supplies its upper-bound input. The replacement of the slopes by one in the Jacobi expression has its own smallness issue at fixed radius. The available fraction of the hidden budget must still pay the $O(m)$ multiplier error with $m$ the actual observed mass. No rate for convergence of the entire cluster constant follows solely from this cell bound.

## Independent reproducible calculation

Run python -B cells_audit.py in papers/III/review. The script is read-only. It uses its own exact elimination of triples of bounding planes in $(w,\gamma,\sigma)$, then the two endpoints in each of $\bar\mu,\epsilon_L$. The resulting three-dimensional vertex counts are 4, 10, 10, 8, 8, 8, 8, 8 and there are 256 extended rows. These counts are not the counts of the four-dimensional branch-split verification in the old ledger. For sufficiency of this smaller test, $v_0$ is convex and
$$
 v_0+p=(\beta+\max\{.2654+1.01v_0,3.01v_0+m_0\})/2.01
$$
is convex. Each margin is consequently concave. Separate upper bounds for $p$ use the increasing branch at vertices and $v_0\ge.1205$ for the decreasing branch. The denominator of $r_\chi$ remains $2.01$ in the clipped calculation.

| Margin | Exact minimum | Class |
|---|---:|---:|
| $3\sigma-v_0+\beta-p-m_0$ | 316177/120600000 | 5 |
| $l+3\sigma-v_0-m_0-p$ | 185463/1675000 | 7 |
| $.36-\mu+2\sigma-v_0-m_0$ | 817/25000 | 1 |
| $.5-r_\chi-4s_0$ | 75419/10050000 | 8 |
| $\beta+2\sigma-v_0-m_0$ | 171097/600000 | 8 |

All five agree exactly with the source. Additional checks cover clipped powers and 18 finite cyclic correlation tests, each with a negative control omitting $1/P$. The cyclic identity was checked numerically at tolerance $10^{-12}$. It tests the convention and prefactor, not the continuous analytic estimates. Initial ledger run 17:18:05.102–17:18:05.284, final expanded run 17:19:03.773–17:19:04.037. An exploratory alternative that attempted to offset the whole factor $\sqrt y$ by changing the lag scale for growing $y$ did **not** pass its enlarged-domain test. With $.01038$ as upper $w$ and $.01539$ replacing $.01459$ the first margin in that modified ledger became $-446623/120600000$. The quantitative result above uses the original lag domain, and makes no such assertion for growing $y$ without the stated weight.

Reviewed SHA-256 prefixes in source order are paired-recovery 748443493c34, analytic-columns 892ab08acd82, fast-reduction bcc478dece6e, cell-correlations ce48c9b61ee7, rational-selection b81e518ade0a, rotation-and-variation be0dd83090d0, signed-cells d8cec6f774d7 and exponent-ledger 7369603b5f61. No source was modified. No external literature check or TeX compilation was performed.
Review closed at 17:21:43 Singapore time.
