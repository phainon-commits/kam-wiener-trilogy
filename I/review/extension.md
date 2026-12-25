# Additional argument for every fixed approximation degree

Independent proposal for Paper I, Astra, 25 December 2026. Keep separate from the checked theorem for m≤A until independently reviewed. It uses the same existence step, the two mean corrections in the exact Jacobi inverse, and the same positive-frequency star. No assumption about the convergence of the infinite Lindstedt series is needed.

## Statement

Fix an irrational rotation with $d_k=|e^{2\pi\mathrm i k\omega}-1|\ge\gamma |k|^{-\tau_0}$ for $k\ne0$, $\tau_0\ge1$. Assume $s\ge0$, $r\ge 2\tau_0+1$, $A=r-s$, and $K_k=k^{-A}d_k^{-2}$ bounded for $k\ge1$. In particular $A\ge2$ by Dirichlet approximation. For any fixed positive integer $m$, let $E_m(t)$ be the best uniform error of a continuous real polynomial of degree at most $m$ on the zero-mean real $A^r$ ball of radius $t$, measured in $A^s$ for the normalized horizontal displacement. For all sufficiently small positive $t$,
$$
 E_m(t)\asymp t\,M,\qquad
 M=M_m(t)=\sup_{k\ge1}K_k\min(1,(tk)^m).
$$
The constants can depend on $m,r,s,\omega$. The polynomial can depend on $t$. The explicit upper polynomial is the Taylor sum through $m$ after truncating the input at the largest dyadic integer at most $c_*/t$. The supremum defining $M$ is over **all** positive integers. This detail matters when $m>A$.

The obstacle in the older proof is the estimate of a Fourier prefix by its largest allowed index when the exponent $A-m$ is negative. The argument below estimates the exact derivative of a high forcing wave instead. It uses the factor $i/p$ at a small output index $i$ for a forcing wave of frequency $p$, and the actual size of the slope at the background. In particular one cannot apply the same derivative bound to an arbitrary right-hand side of the cohomology equation.

## 1. Three pieces of a first-difference inverse

Use a frequency scale $L\ge1$, a small radius $0<t\le1$, and
$$
 N=\min(L,t^{-1}),\quad
 Z^2=M L^A\min(1,tL)^{-m},\quad
 Z_0=Z(N/L)^{A/2}.
$$
For every integer $k\ge N$ one has $d_k^{-2}\le Z^2(k/L)^A$, since $\min(1,tk)\ge\min(1,tL)$. The letters $N,L$ may be real. The Fourier blocks below are sets of integer indices.

Partition the positive and negative nonzero indices into $0<|i|\le L$ and $B/2<|i|\le B$ for $B=2L,4L,\ldots$. Use $B=L$ for the first block. At each block let $q\le8B<q^+$ be consecutive convergent denominators, using the strictly increasing list. For both normalized inverses $I_\pm$ use the same partition $G,B_0,S$ into disjoint Fourier sets as follows.

* If $q\ge N$, put the whole block in $G$. By best approximation and the separation of the points $i\omega$, the sum of $d_i^{-2}$ over the block is at most $C d_q^{-2}\le C Z^2(B/L)^A$. Indeed the differences of the retained indices have size at most $2B$, and the same separation holds from zero.
* If $q<N$, write $l=\lceil N/q\rceil$. Then $N\le lq\le2N$ and $d_{lq}^{-1}\lesssim Z_0$. In this case $q^+>8B$. On every multiple $i=u q$ in the block or in its prefix, $|u|\|q\omega\|_{\mathbb R/\mathbb Z}<1/8$. Thus $d_i\asymp |u|d_q$ and $d_i^{-1}\lesssim Z_0 N/|i|$ by $d_{lq}\le l d_q$. On the nonmultiples the rational approximation gives $d_i^{-1}\lesssim q$. This too is $O(Z_0)$ because $d_{lq}^{-1}\gtrsim q^+/l\gtrsim q$. Put the rows $|i|<N/4$ of this block in $S$, and all its remaining rows in $B_0$. In particular, $S$ occurs only in the first block.

The multiplier bounds on $B_0$ and $S$ are $C Z_0$ and $C Z_0 N/|i|$, respectively. For $G$, on a strip loss $c/L$ the inverse costs $O_c(Z)$ from strip supremum to strip Wiener norm. This follows by Cauchy–Schwarz and Parseval on the boundary lines, since the sum over $G$ of $d_i^{-2}\exp(-c'|i|/L)$ is $O_{c'}(Z^2)$. From strip Wiener to strip Wiener its cost on the same loss is also $O_c(Z)$. These bounds allow a fixed finite number of losses of smaller constant multiples of $1/L$. They use no monotonicity of $k^{A-m}$.

## 2. A localized estimate for the true Jacobi derivative

Write $|\cdot|_\rho$ for strip supremum and $\|\cdot\|_\rho$ for the exponentially weighted Wiener norm including constants. Suppose an exact lift $h=\mathrm{Id}+u$ is analytic on width $c/L$ and satisfies
$$
 \|h'-1\|_{c/L}\le C_1/N,\quad
 \|h'-1\|_{c/L}\le \epsilon_0,\quad
 |e(\pm p u)|_{c/L}\le C_2,\qquad L/2\le p\le L,
$$
where $p$ is integral, $e(x)=\exp(2\pi\mathrm i x)$, and $\epsilon_0$ is a sufficiently small absolute constant. For a real analytic lift the last condition follows by reality and the slope bound. For complex lifts we verify it explicitly in Section 3.

We claim that the normalized derivative of the displacement in either forcing direction $e_{\pm p}$ obeys
$$
 \|\mathcal J_h e_{\pm p}\|_{A^s}\lesssim L^s Z^2.                 \tag{1}
$$
Consider the positive sign and set $f=e(p h)$, $b=h'f$. The other sign gives the same estimates, even at a complex background. By differentiation,
$$
 \widehat b(i)=(i/p)\widehat f(i),\qquad \widehat b(0)=0.
$$
On a strip of width $c'/L$ the following estimates hold:
$$
 |b|_{c'/L}\lesssim1,\qquad \|f\|_{c'/L}+\|b\|_{c'/L}\lesssim (L/N)^{1/2},\qquad
 \sum_{0<|i|<N/4}\frac{|\widehat f(i)|}{|i|}\lesssim N^{-1}.   \tag{2}
$$
Indeed $F=e(pu)$ has strip supremum $O(1)$ and $|F'|_{c/L}\lesssim L/N$. With $J=L/N\ge1$, boundary Parseval bounds the squared exponential coefficients of $F$ weighted by $1+(k/J)^2$ by a constant. Cauchy–Schwarz gives the Wiener norm $O(\sqrt J)$, and multiplication by $e_p$ costs a constant on this strip. The last inequality in (2) uses $|i-p|\ge L/4$ on the indicated rows, Parseval on $F'$ and $\sum_{i\ne0}i^{-2}<\infty$. It also holds with exponential weights of width $O(1/L)$ there.

For the first inverse $z=I_- b$, the $G$ rows cost $O(Z)$, the $B_0$ rows cost $O(Z_0\sqrt{L/N})$, and the $S$ rows cost $O(Z_0(N/L)\sqrt{L/N})$ by the exact factor $i/p$. These are all $O(Z)$ because $A\ge2$. For the unperturbed product $I_+ I_- b$, the $G$ and $B_0$ estimates now give $O(Z^2)$ on a smaller strip; on $S$ the two multipliers have identical Fourier support, and the cost is at most
$$
 C Z_0^2 (N^2/L)\sum_{0<|i|<N/4}|\widehat f(i)|/|i|
       \lesssim Z_0^2 N/L.
$$
For the middle multiplier $c_h=(h'T_\omega h')^{-1}$ one has $\|c_h-1\|\lesssim1/N$. The compatibility constant $c_1=-\langle c_h z\rangle/\langle c_h\rangle$ is $O(Z/N)$ since $z$ has zero mean. Therefore $c_h(z+c_1)-z$ has Wiener norm $O(Z/N)$. The remaining single inverse costs at most $O(ZN)$ between strip Wiener spaces by the three multiplier bounds. This gives $O(Z^2)$ also for the perturbation. The outer multiplication by $h'$ and subtraction of the normalization constant have uniformly bounded norms. A final strip loss costs $O(L^s)$ for the output weight. This proves (1), including $p=1$ when allowed. No off-diagonal term was assigned the cancellation of a diagonal pair.

## 3. Which analytic backgrounds satisfy the estimates?

Use the inverse-reparameterization Newton lemma of Paper I. All force cutoffs are finite here. The real solution is the increasing normalized solution, and all complex continuations agree with it on their common real parameter ranges. Local analyticity along a finite forcing line follows by starting Newton at its exact lift, with scaled smallness on a common smaller strip. Thus the derivative along a physical shell is the exact normalized Jacobi derivative. One may equivalently construct all partial shells on the same scaled strip, use local complex continuation about each real interpolation point, and differentiate there.

For the upper bound, at scale $L$ and $0\le\theta\le1$ use the interpolated force
$$
 \lambda(\Pi_{L/2} f+\theta(\Pi_L-\Pi_{L/2})f),\qquad \|f\|_{A^r}\le1.
$$
For real $\lambda=t$ the slope deviation on a common strip $c/L$ is $O(t)\le C/N$. For complex $|\lambda|\le c_0/L$ the displacement and slope deviations are $O(|\lambda|)$ there, giving $|e(\pm p u)|\le C$. Both follow by the ordinary dyadic continuation including a partial final shell. Holomorphic dependence in $\theta$ on a neighborhood of the real segment for the complex estimates follows, for example, by allowing $|\theta|\le2$ and reducing $c_0$. We use no high-order analyticity of the full real input map.

For the lower bound, take a large integer $q>2m$, set $L=q$, $p=q-m$, $N=\min(q,1/t)$, and take
$$
 a\cos(2\pi x)+b q^{-r}\cos(2\pi p x),\qquad |a|\le c_a/q,\quad |b|\le c_b/N.
$$
The first pair alone has an analytic solution on a fixed strip with displacement and slope deviation $O(|a|)$. On a common strip of width $c/q$ the initial high-pair defect is $O(|b|q^{-r})$, and its coarse scaled size is $O(|b|q^{2\tau_0+1-r})\lesssim c_b$. The **incremental displacement** is $O(|b|q^{2\tau_0-r})\lesssim |b|/q$ in strip Wiener norm, and its derivative is $O(|b|)$. Thus the total displacement has norm $O(1/q)$, including for complex $b$ with $tq\gg1$. The slope deviation has norm $O(1/N)$ and is uniformly small. These facts give both signs of the exponential bound, with fixed constants. The step cancels the forcing by inverse reparameterization and converges normally on smaller closed polydisks. No estimate of the form $q|b|=O(1)$ was used. In contrast, a fixed complex carrier radius independent of $t$ need not give $\|h'-1\|=O(1/N)$ when $r=2\tau_0+1$.

For both constructions, on every complex line considered, the derivative equation has zero weighted mean in its source, since the kick direction has a periodic primitive. The two scalar corrections and the final normalization are exactly those of the finite-label Jacobi formula. Uniqueness of this analytic derivative follows from the two first-difference equations and $\langle h'\rangle=1$.

## 4. Approximation and the lower certificate

Integrate (1) over the interpolation in Section 3, writing $a_L=\|(\Pi_L-\Pi_{L/2}) f\|_{A^r}$ for dyadic $L$ starting at one. Since $r=s+A$, on the real interval at $t$ and on the disk used for Cauchy,
$$
 \|W_L(\lambda)\|_{A^s}
 \lesssim |\lambda|a_L L^{s-r} Z^2
 =|\lambda|a_L M\min(1,tL)^{-m}.
$$
The estimates are uniform over the partial shell because each solution can be constructed on the same width. The real series converges in $A^s$ for each input. Choose $L_0$ the largest dyadic integer with $L_0\le c_*/t$ for a small fixed $c_*$. For $L\le L_0$, the degree-$m$ Taylor remainder at $t$ is bounded by $Ct a_L M$ by applying Cauchy to $W_L(\lambda)/\lambda$ on the $c_0/L$ disk, taking $c_*<c_0/4$. For larger $L$ bound the entire real increment by the same quantity with a constant allowed to depend on $m,c_*$. The low-shell polynomials telescope and $\sum_L a_L\le1$. This proves the upper bound with the stated continuous polynomial on the whole space.

Choose $q$ with $K_q\min(1,(tq)^m)\ge M/2$. If $q\le2m$, use the fixed low ray as in the original proof. Otherwise apply (1) and the complex two-parameter construction in Section 3. Writing $S(a,b)$ for the displacement, integrate along the segment in $b$ to obtain
$$
 \|(S(a,b)-S(a,0))/b\|_{A^s}
     \lesssim M\min(1,tq)^{-m}\le2 K_q
$$
up to the common multiplicative constant. The quotient is holomorphic across zero. Take the real forward steps $h=\kappa\min(t,1/q)$ and $k=\kappa t$. With $R_a=c_a/(2q)$, $R_b=c_b/(2N)$, both $mh/R_a$ and $k/R_b$ are $O_m(\kappa)$ because $tN\le1$. All real forces are in the ball when $(m+1)\kappa\le1$. The mixed difference kills all degree-$m$ polynomials, while the all-positive star gives at least $c_m h^m k q^m K_q$ at weighted output $q$. The rest of the analytic series has norm bounded by the same scale times $C_m(mh/R_a+k/R_b)$, directly by the quotient bound and geometric summation on the two radii. Fix $\kappa$ small and divide by $2^{m+1}$. This gives the matching $ctM$ lower bound. This last calculation requires no prior boundedness of $P_{m+1}$ and no choice of a maximizing polynomial.

## 5. Why one cannot always use convergent rows

For a single fixed irrational take partial quotients equal to the current denominator after an arbitrary finite start, so every later denominator $q$ has successor $q^+\asymp q^2$. Take $r=8,s=0,A=8,m=12$ and $t=q^{-5/4}$ at these denominators. This is within the existence hypothesis with $\tau_0=2$. Every sufficiently late denominator $Q$ has $K_Q\asymp Q^{-4}$. Over the denominators up to $q$ the maximum is of order $t^{12}q^8=q^{-7}$, and from $q^+$ onwards it is of order $q^{-8}$. For $l=\lfloor q^{1/4}\rfloor$, the multiple $l q$ satisfies $d_{lq}\asymp l d_q$, $tlq\asymp1$, and
$$
 K_{l q}\min(1,(tlq)^{12})\asymp q^{-4}l^{-10}\asymp q^{-13/2}.
$$
This beats the entire denominator-only expression by a factor of order at least $q^{1/2}$. It also illustrates why using the previous prefix proof with a negative exponent would not prove the new theorem. The older reduction to convergents for $m\le A$ is unchanged. For bounded type the all-integer formula gives the same saturation already obtained by the earlier separate argument.

## Verification boundary

Singapore time 16:30:57–16:30:58, 25 December 2026. An in-memory python -B test sampled four continued-fraction strings, five initial scales, three block multiples, four values of N and four (A,m) pairs. Among 960 configurations, 804 used the separated part and 156 the small-denominator alternative, including 7,992 index visits to the low subrange. For these samples the maximum ratio of the positive inverse-square prefix through B to $d_q^{-2}$ was below 1.641, and the ratio $d_i^{-1}/[d_{lq}^{-1}(1+N/i)]$ in the other branch was below 0.998. Rational truncations were used strictly below the last denominator. The proof only uses absolute comparison constants. These checks exercise the arithmetic partition, not the infinite-dimensional estimate. Independent review of the localized operator and complex parameter range is recommended before adding this extension to the paper.
