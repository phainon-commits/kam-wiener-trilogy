# Paper III · Transition of the leading constant

The entry points are [PaperCluster](../KAM/III/PaperCluster.lean) and [PaperClusterData](../KAM/III/PaperClusterData.lean). Here $k=N+1$, $r=5.01$, $s=r+2$, and $P,Q$ are the consecutive jump denominators. The radius may vary with $N$ and with the pair. Write
\[
  T=tQ^3/P^r,\qquad m=\|\Pi_N f\|,\qquad
  \Lambda(c)=\max\{(PQ)^2k^{-r-2},\,cQ^{2-r}\}.
\]
The proof retains the maximum, since a single hidden column must satisfy one of the frequency estimates.

## Passage to the actual errors

* [ProfileCluster](../KAM/III/ProfileCluster.lean) separates four inputs. They are the upper and lower linear rows, an upper bound along the actual observed path, and two admissible forces with identical observations. [ProfileClusterPhysical](../KAM/III/ProfileClusterPhysical.lean) uses [ProfileLinearUpper](../KAM/III/ProfileLinearUpper.lean) and [ProfileRealization](../KAM/III/ProfileRealization.lean) together with that path bound.
* The lower test compares two lifts in the same information fiber. The factor $2$ in the test cancels the loss in the diameter bound for an arbitrary recovery scheme. The upper estimate uses the actual truncation scheme. The linear estimates carry $P^{-0.01}+P/k$, while the two nonlinear estimates carry $P^{-0.0000002}+P/k$.
* [SharpUnified](../KAM/III/SharpUnified.lean) uses the thin projection supplied by [PaperCentral](../KAM/III/PaperCentral.lean). For a real unit column $v$ at hidden frequency $L$ it keeps the inequality
  \[
   4\pi^2(t-m)\|v\| \le t\,\Lambda(C(T))
       \bigl(1+D(P^{-0.0000002}+P/k)\bigr).
  \]
  The left side vanishes at $m=t$. Division by the remaining budget occurs only on the strict branch.

## Selection of the leading rows

[SharpLow](../KAM/III/SharpLow.lean) treats $8L<Q$. [SharpSingleBand](../KAM/III/SharpSingleBand.lean) treats large carriers. The intermediate case combines [SharpHighColumn](../KAM/III/SharpHighColumn.lean) and [SharpMid](../KAM/III/SharpMid.lean).

The retained band is centered at the carrier, with width proportional to $m+P^{-0.0005}$. The energy estimate and the arithmetic prefix remove rows with $Qd_i>P^{0.04}$. [SharpLabel](../KAM/III/SharpLabel.lean) assigns integer labels $i=aQ+\ell P$ to the remaining rows. The leading label $a=1$ can occur only near $Q$, and in that region all retained labels have $a=1$. For $a\ge2$ [SharpHigherSum](../KAM/III/SharpHigherSum.lean) gives a total at most $3$. For the first label, folding the bounded field onto the progression gives the variational upper bound $\mathcal K$. [SharpCoverage](../KAM/III/SharpCoverage.lean) isolates the case needing the finer profile.

## The observed path at small budget

[SharpTransition](../KAM/III/SharpTransition.lean) supplies the transition estimate in this last case. Here $k\ge P^{1.1}$, $T\le P^{0.0001}$ and $t\le8P^{-0.1499}$. Put
\[
 H=\lfloor P^{0.001}\rfloor,\quad J=HP,\quad
 M=\lfloor P^{0.98}\rfloor .
\]
In particular $J\le N$ for sufficiently large pairs.

1. **Initial segment.** The proof moves the first cutoff from $P^{0.8}$ in the text to $P^{0.98}$. [SharpStartPrefix](../KAM/III/SharpStartPrefix.lean) uses a fixed prefix weight of exponent $100$. For $S\le P^{0.98}$ and $x\ge P$, the relation $S^{100}\le P^{98}\le P^2x^{96}$ absorbs $x^4$. For smaller rows the denominators before $P$ suffice. Splitting again at $S=P^{1/2}$ gives
   \[
      S^{4+3-r}\le P^{0.995}\quad(S\le P^{1/2}),\qquad
      P^2 S^{3-r}\le P^{0.995}\quad(S\ge P^{1/2}).
   \]
   [SharpStartMoment](../KAM/III/SharpStartMoment.lean) consequently bounds the real third derivative by a constant times $P^{0.8451}$.
2. **Middle segment.** [SharpTestBand](../KAM/III/SharpTestBand.lean) applies an even nonnegative Fourier test to the differential along successive real increments. The norm differences telescope. [SharpMiddlePath](../KAM/III/SharpMiddlePath.lean) tests the same displacement twice, once on the nonzero rows $nP$ with $|n|\le H$ and once on their complement. The path costs at most $m$. Real inputs are retained until the two complex columns can be paired at a fixed real lift.
3. **Relative cost.** [SharpResMass](../KAM/III/SharpResMass.lean) applies the signed input estimate to the actual transported wave. On the progression, [SharpResInverse](../KAM/III/SharpResInverse.lean) retains the factor $Q^2/(4\pi^2n^2)$. The extra $n^2$ in the phase norm cancels. The change of cutoff permits the uniform $Q^2$ prefix, since $0.1002+0.00701-0.1499<-0.005$. [SharpPickEval](../KAM/III/SharpPickEval.lean) rescales the retained displacement into a real mean-zero phase. The conversion to radians and then to the objective supplies two factors $2\pi$. [SharpBudgetScale](../KAM/III/SharpBudgetScale.lean) verifies the resulting leading factor $(L/Q)(m/t)$ exactly. In particular the estimate remains relative as $T$ decreases to zero.
4. **Residual phase.** [SharpLatePath](../KAM/III/SharpLatePath.lean) pays for all increments after $J$ at once, allowing for hidden modes already on the path. [SharpBuildSplit](../KAM/III/SharpBuildSplit.lean) combines this with the exact complement from step 2. The decomposition is an equality between the true real lifts and the phased approximation plus a continuous remainder.
5. **Optimization.** [SharpRetainedScore](../KAM/III/SharpRetainedScore.lean) uses the short-window estimate on the initial lift. The weighted sum outside the retained interval costs at most $64P^{-c_0}$. Writing $x=m/t$ and $u=2\pi\|\psi\|_{A^s}/T$, the inequality $u\le(1+\varepsilon)x$ gives $1-x\le (1-u)_++\varepsilon$. This covers phases with $u>1$.

## Constants and the crossover

[Profile](../KAM/III/Profile.lean) defines the phase budget and the measurable-field extremum. [PaperPeriodic](../KAM/III/PaperPeriodic.lean) passes from the interval integral to the periodic formulation. The polar factor of a maximizing dual series is a periodic maximizer of modulus one. At zeros of the series we use the value one. [PaperGolden](../KAM/III/PaperGolden.lean) identifies $w_1=\varphi^4$. [ProfileClusterAsymptotic](../KAM/III/ProfileClusterAsymptotic.lean) handles the rounded crossover cutoff and the limiting powers. [ProfileCertificateActual](../KAM/III/ProfileCertificateActual.lean) connects the analytic extremum to a finite rational enclosure. The displayed interval for $\mathcal K/\varphi^4$ uses the endpoints in the theorem.

[PaperClusterLimit](../KAM/III/PaperClusterLimit.lean) treats the more general sequences described after the theorem. From $k/k_*\to1$ it obtains $P/k\to0$ and $k/Q\to0$, hence eventual membership in the second range. After normalization by $Q^{2-r}$ the two leading maxima tend to $W$ and $C(T_1)$. The limiting risk ratio is $C(T_1)/W$ for finite $T_1\ge0$ and $\mathcal K/W$ for an infinite limiting budget. No prescribed rate of convergence is required.
