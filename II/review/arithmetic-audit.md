# Paper II — arithmetic review and recommended scope

Astra, Singapore, 25 December 2026. Start 16:50:36. This report and record-lemma.tex are independent review material. The new fixed-rotation proof and counterexample should be cold-read before incorporation.

## Recommendation

Use uniform.tex, the column and lower-test portions of gcd.tex, and the first part of project.tex. This supports a closed high-regularity law, a necessary and sufficient **class** criterion throughout the allowed range, and the fixed-rotation criterion below. Include the positive two-term region from phase.tex. The general spectrum and necessity proof for reducing to one observed harmonic require substantial additional constructions. I would reserve those for separate work. The class criterion needs very little extra work after the column sandwich.

I checked joint-fourier-recovery.tex, regularity-extension.tex, linear-tail-criterion.tex, general-class-and-gap.tex, historical-divisors.tex, type-two-threshold.tex and type-two-active-gap.tex. In paired-mode-followup/full I checked uniform.tex, gcd.tex, phase.tex, project.tex, repeat.tex and spectrum.tex, with selected interfaces in compression.tex, gap.tex, all-cutoffs.tex and lock.tex. My review of project.tex concerns the projected law, excluding the numerical search and metric sparsification. I did not audit the entire simultaneous spectrum. The results below use the broader hypotheses in uniform.tex. The restrictions on A and delta in the older notes cannot simply be dropped in their original proofs.

## 1. Reduction

Take $d_i\ge\gamma i^{-\tau}$, $\tau\ge1$, $r\ge2\tau+1$, $0\le s\le r-2\tau$, $A=r-s$, $k=N+1$, $P\le8k<Q$ consecutive denominators. Use the last copy of a repeated initial denominator. Put
$$
 G(k)=(PQ)^2 k^{-A-2},\quad
 S_P=\sup_{q\ge Q,\ q\ {\rm convergent}}q^{-A}(q^+)^2,\quad
 X_P=(P^2Q^2/S_P)^{1/(A+2)},\quad D_q=q^{2-r}(q^+)^2.
$$
Here $D_q$ always uses a convergent. For $C_P=\max_{q\le P}D_q$ over convergents and $T_P=\max(1,D_P)$,
$$
 \rho\asymp\max(G(k),S_P),\quad
 H(C)=\max(\rho,G(k)\sqrt{tk C}/P),\quad
 t H(T_P)\lesssim J_N^s(t)\le B_N^s(t)\lesssim t H(C_P).
$$
The tail formula follows from gcd.tex 265–278. The prefix through $P$ is bounded by $G(k)$, and if $P>k$ evaluating the first eligible multiple still costs only a fixed factor since $P\le8k$. The suffix starts at $Q>8k$. No assumption that a later block contains an integer is needed. A certified finite calculation of the future supremum needs additional tail information at $A=2\tau$.

The lower bound needs only the observed pair $1$ or $P$. At $P>N$ the proposed extra factor is already bounded, since $k\le P$ and $D_P\lesssim P$. At $N=0$ use the zero observation. A sine prescribed in the **displacement** need not be a one-frequency **force**. The true one-frequency test is gcd.tex 136–237. The first correction at the identity has size $m q^{-r}d_q^{-2}$ with edge size $m q^{-r}d_q^{-1}$. Their exact relation to the defect gives the relative estimate via compression.tex 87–118. On the rescaled strip the inverse phase has curvature bounded from below on a fixed arc. Localizing there, Parseval and the oscillatory second derivative bound give the square-root Wiener mass. Reverse the coefficient integral by the real lift and average over carriers. The number of contributing carriers is $O(k/\gcd(P,q))$. A prescribed carrier would not give this conclusion.

On general backgrounds the strip curvature estimate comes from prefix separation below $Q$ and the common tail above $Q$ on the active range of gcd.tex 55–82. The third derivative costs $O(tP^2)$ by splitting at $P$. Off-band integrations by parts, long multiplier shifts and the inner scalar cost $O(G(L))$ including the output weight. Keep the strip until the last multiplication so no separate $s\le r-2\tau-1$ is necessary. Central inverse weights on nonzero residues have square sum $O(P^2)$, and on zero residue the weight is comparable to $PQ/L$. Shifted Cauchy–Schwarz works at every convolution shift. The packet estimate gives the upper historical maximum, reduced by best approximation since $r>2$.

For project.tex 52–130 mixed residues lose the additional $L/Q$. The zero-to-zero middle-multiplier error is $O(t)$ times projected mass. In lines 101–113 the powers $1/A,1-\xi$ sum to at most one for $\xi=\min(1,4/A)$. The inequality $\lambda_2+\xi\ge2$ follows from $\lambda_2\ge2-1/\tau$ and $A<2\tau+2\le4\tau$ when $\lambda_2<2$. The residual $H(T_P)$ is absorbed in both directions by the zero observation or the selected single real pair. No metric-compression hypothesis is needed for the projected law alone. The relative error of uniform.tex is a stronger statement than this order comparison. The maximum with $\rho$ in its path bound must remain, as must the budget fraction for the common observation.

## 2. All-type class criterion and high regularity

Put $\eta=\min(1,r-2\tau-1)$. Then $C_P\lesssim P^{1-\eta}$. The extra factor relative to $\rho$ is largest at the continuous crossing $X_P$, or smaller if this lies outside the block. Since
$$
 X_P\le (P^2Q^A)^{1/(A+2)}\lesssim P^{(2+\tau A)/(A+2)},
$$
the property that **each** fixed rotation of the indicated type has $J_N^s(t)\asymp t\rho$ uniformly in all cutoffs and small radii holds when
$$
 (\tau-1-\eta)A\le2\eta .
$$
The same holds for truncation. For strict failure choose $1<\tau'<\tau$ close enough that strict failure persists with $\eta'=\min(1,r-2\tau'-1)$. This ensures $A>2\tau'$ even at the weighted endpoint. Use isolated jumps $Q\asymp P^{\tau'}$, adding ones until the next initial denominator $H$ satisfies $H^{2\tau'-A}\le Q^{2-A}$. All subsequent peaks are covered. Then $S_P\asymp Q^{2-A}$ and $T_P\asymp P^{1-\eta'}$. Choose $k$ nearest $P^\alpha$ with $1+\eta'<\alpha<(2+\tau'A)/(A+2)$ and $t=P^{-\epsilon}$ for $0<\epsilon<\alpha-1-\eta'$. The gain diverges by the true lower estimate. This is one fixed rotation. Its type is an **upper bound**, without requiring the irrationality exponent to be exactly prescribed.

For $r\ge2\tau+2$, both historical and baseline maxima are comparable to one. The two-term formula is $t\max(\rho,G(k)\sqrt{tk}/P)$, even at $A=2\tau$. The fixed-rotation iff is $\sup_P X_P/P^2<\infty$, equivalently $\sup_P Q^2/(P^{2A+2}S_P)<\infty$. The universal criterion reduces to $(\tau-2)A\le2$. At $\tau=2,s=0,5\le r\le6$ the class inequality is $r^2-4r-10\ge0$, giving **$2+\sqrt{14}$** including equality.

## 3. Fixed rotation beyond the high-regularity formula

See record-lemma.tex for the full argument. The condition
$$
                        \sup_P X_P T_P/P^2<\infty
$$
is necessary at all types, and sufficient whenever the two-term formula with $T_P$ is known. The proof in the companion file shows it is also sufficient across **every** allowed weight at $\tau\le2$, even where individual cutoffs may have a multimode gain. For this range $X_P\le Q\lesssim P^2$, so it is equivalent to $\sup_P X_P Q^2/P^r<\infty$. The simplification tests the criterion at the earlier denominator responsible for the largest historical weight. This is a global-in-cutoff argument. It does not identify the true scale on a given cutoff in a block that fails the criterion.

At every type the same crossing gives a sufficient condition with $C_P$ replacing $T_P$. Neither a fixed-rotation necessity statement for that stronger condition nor a universal fixed-rotation iff with $T_P$ alone follows from the two arithmetic bounds.

**Explicit failure of sufficiency at higher type.** The short example in record-lemma.tex uses $\tau=3,r=A=7$ with $q\mid P$, $q\asymp P^{.28}$ and $Q\asymp P^{2.28}$. The baseline criterion holds everywhere while a single earlier observation gives actual gain at least $cP^{.01}$ along a sequence. It avoids any repeating-arc theorem.

Even checking the best single observed pair at every cutoff is unsafe at higher type if one uses the repeating-arc theorem. For $\tau=3,r=A=7$ take $V\to U\asymp V^2\to P\asymp U^{50/19}\to Q\asymp P^{113/50}$ with isolated stages. Delay each new $V$ to at least the twentieth power of the preceding $P$, and further so that all preceding curvature maxima are at most the new $P^{.01}$. At $P$, $D_U\asymp P^{.10}$ but $\gcd(U,P)=1$ and $D_V\lesssim1$, so the single-observation maximum after convergent reduction is at most $C P^{.01}$. Here $X_P\lesssim P^{1.98}$. At $U$, $X_U D_U/U^2\lesssim P^{-7/90}$ by $S_U\gtrsim P^{-2.48}$ and earlier weights are smaller. At $V$, $S_V\gtrsim P^{-.66}$ from $U$, so $X_V\lesssim P^{1.724/9}$ and the delayed history $O(P^{.01})$ suffices since $V^2\asymp P^{.38}$. At ordinary steps $X_d\lesssim d$ and $C_d\lesssim d$ suffice. Meanwhile $V\asymp U^{1/2}$ and $P V^6\lesssim U^7$ meet repeat.tex 17–37. At $k$ nearest $P^{1.98},t=P^{-.04}$ the actual gain over $t\rho$ is of order $P^{.02}$. This second example depends on the nontrivial repeating-arc result and can be omitted from Paper II.

## 4. Distinct near-critical threshold

For $\tau=2$ a single observed force frequency at an arbitrary position is comparable to the baseline with $T_P$ throughout the admissible range, by the rational residue bound of phase.tex 52–83 and 156–161. Since $k\lesssim P^2$ the 1 in $T_P$ can be absorbed. On the full ball the sufficient condition $A(6-r)\le4(r-4)$ gives **$1+\sqrt{17}$** when $s=0$. This concerns matching the potentially amplified single-observation law. It is strictly weaker than matching the linear tail at zero.

The older historical-divisors.tex 83–124 separates two arithmetic estimates only. In particular the $5.01$ rotation with slow preceding growth is not evidence for actual multimode divergence. A proof of sharpness must use the changed history in repeat.tex or an equivalent real-force construction. For the threshold at $\tau=2,s=0$ alone take $5\le r<1+\sqrt{17}$, $\lambda=(r-2)/2$, $\beta_*=(r-\lambda)/2$, choose $\beta<\beta_*$ very close and $\lambda<\alpha<\min(2,r-2\beta,(2+r\beta)/(r+2))$. Use $U\asymp V^2,P\asymp U^2,Q\asymp P^\beta$ separated by ones, delayed to suppress the next peaks. At $k\asymp P^\alpha,t=P^{-\epsilon}$, $0<\epsilon<\alpha-\lambda$, the single-observation law is linear whereas the repeating-arc lower bound gains $P^{(\alpha-\lambda-\epsilon)/2}$. Its assumptions hold because $V\asymp U^{1/2}$ and $2+(r-1)/2\le r$. Moreover in this specialization $K_0/V\gtrsim tk/U^{r-2}\to\infty$ in repeat.tex 119–165. Thus one may take $K$ a multiple of $V$ and omit the entire auxiliary frequency $d$. The mixed-profile correction, physical force cost and normalization still need proof.

I traced the budget, cutoff and mask cancellation in repeat.tex including the links to lock.tex. The arbitrary cell heights require the square-root loss in their slow scale. Take the exact mask factor before separate phase translations. Parseval after force cutoff gives the stated $O(tU/\sqrt{kP})$ loss. At $r=5.01$, the new and old rotations share the last two jump exponents. The gain exponent $3911/1402000$ is realized by the new history and is not a general formula for the old one.

## Evidence and limits

A python -B in-memory exact rational check from 16:54:39.275 to 16:54:41.443 exercised 45,551 parameter triples with $\tau$ from 1 to 2, $\delta$ from 0 to 1 and eleven output weights per pair. All passed the class crossing identity and equivalent two-term region test. All 120 grid cases outside that region passed the record-lemma inequalities. Both explicit larger-type exponent calculations and the $5.01$ crossing and gain arithmetic passed. These tests check algebraic interfaces, not the analytic Newton or oscillatory-integral estimates. No external materials were consulted. An interrupted report-writing request was reissued after a new instruction. No original file was changed.
At 16:58:02.323–16:58:02.427 a second exact rational check verified all displayed short-counterexample exponents, including the signs of both criterion margins and the gain. The TeX fragment passed delimiter balance. It was not compiled separately. Review closed at 16:58:08 Singapore time.
