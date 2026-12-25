# Reducing the arithmetic suprema in Paper I

Independent review, Astra. Singapore, 25 December 2026, started at 16:34:47. Notation follows introduction.tex, lines 41–42, 64–73, 100–101 and 132–134.

## A single selection lemma

Let $d_k=|e^{2\pi\mathrm i k\omega}-1|$ for irrational $\omega$ and let $\mathcal Q$ be the strictly increasing sequence of convergent denominators including 1. When 1 is repeated use the later convergent. Fix $B\ge0$, $m\ge0$ and real $N,X\ge1$. Put
$$
 W(k)=k^{-B}d_k^{-2}\min\{1,(k/X)^m\},\qquad
 S=\sup_{k\in\mathbb N,\ k\ge N} W(k).
$$
For each $y\ge1$ choose consecutive denominators $q\le y<Q$ and let
$$
 p(y)=\min\{Q,q\lceil y/q\rceil\}.
$$
Use the candidate set
$$
 \mathcal C=\{q\in\mathcal Q:q\ge N\}\cup\{p(N)\}
 \cup\{p(X)\;\text{if }m>B+2\text{ and }X>N\}.
$$
Then
$$
 \sup_{k\in\mathcal C} W(k)\le S
 \le (\pi/2)^2 2^{B+2}\sup_{k\in\mathcal C} W(k).
$$
In particular, this requires at most two additional rows **in total**. The comparison constant is independent of $m,\omega,N,X$. Infinite suprema are allowed.

**Proof.** Write $q\le k<Q$ for consecutive denominators. If $k\ge Q/2$, then $d_k\ge d_q>d_Q$ by best approximation, and $W(k)\le2^B W(Q)$. Suppose $k<Q/2$. For $q\nmid k$, the convergent $a/q$ gives
$$
 \|k\omega\|_{\mathbb R/\mathbb Z}\ge1/q-k/(qQ)>1/(2q),
 \qquad d_k^{-1}\le q/2\le (\pi/2)(q/k)d_q^{-1}
$$
since $d_q\le2\pi/Q$. For $k=lq$, one has $l\|q\omega\|<1/2$, so $d_k\ge4l\|q\omega\|\ge (2/\pi)l d_q$. Thus for both cases
$$
 W(k)\le (\pi/2)^2 E_q(k),\qquad
 E_q(y)=q^{-B}d_q^{-2}(y/q)^{-B-2}\min\{1,(y/X)^m\}.
$$
For any multiple $lq$, $W(lq)\ge E_q(lq)$ by $d_{lq}\le l d_q$. Also $W(Q)\ge E_q(Q)$ since $d_Q<d_q$.

On $[\max(q,N),Q]$ the function $E_q$ has exponents $m-B-2$ before $X$ and $-B-2$ afterwards. Its maximum occurs at the left endpoint if $m\le B+2$, and otherwise at the projection of $X$ onto this interval. At a denominator endpoint we already have a selected row. At an interior cut $y=N$ or $X$, the selected row lies between $y$ and $2y$ and is either a multiple of $q$ or $Q$. Hence $W(p(y))\ge E_q(p(y))\ge2^{-B-2} E_q(y)$. This proves the claimed estimate. All selected rows obey the cutoff. $\square$

## Consequences

* For $H_{n,k}$ take $B=A-n+1$, $m=0$. The unrestricted supremum is exactly the supremum over denominators if $B\ge0$, because $k^{-B}$ is nonincreasing and $d_k\ge d_q$ on $[q,Q)$. For $B<0$ both suprema are infinite. Under boundedness one necessarily has $B\ge2$. For a strict tail $k>J$ use $N=\lfloor J\rfloor+1$. The one extra row $p(N)$ matters. For instance, with $Q\asymp q^2$ throughout the sequence and $B=8$, the row $2q$ is of order $q^{-4}$ while the denominator tail after $q$ is of order $q^{-8}$. For $\Phi_A(N)$ take $B=A$ and $m=0$.
* For $D_n(t)$ take $B=A-n+1$, $m=1$, $X=1/t$, $N=1$. Under the paper's coefficient hypothesis the restriction to denominators is exact since $B\ge2$.
* For $M_m(t)$ take $B=A$, $X=1/t$, $N=1$. The restriction to denominators is exact for $m\le A$ by monotonicity of the factor outside $d_k^{-2}$. It is valid up to constants for **all** $m\le A+2$, including equality. For $m>A+2$ the only extra row needed is $p(1/t)$. No intermediate row is required in any other gap. The model in extension.md §5 shows that removing this row in general fails. The arithmetic reduction concerns comparability and does not assert that an actual maximizer is among the selected rows.

## Sharpness of the threshold

For every $A>2$ and $m>A+2$ choose $1<u<A/2$ and prescribe each sufficiently late partial quotient as $\lfloor q^{u-1}\rfloor$, so $Q\asymp q^u$. If the paper's existence hypothesis is wanted as well, assume $r>3$ and choose $u\le(r-1)/2$. The rotation satisfies the coarse bound with exponent $u$ by best approximation. Set $b=A-2u>0$ and choose $0<\delta<(u-1)b/(A+2)$. For $X=q^{1+\delta}$ all denominators up to $q$ give at most $O(q^{-b-m\delta})$ because $m>b$. Those from $Q$ onward give at most $O(q^{-ub})$. Yet $l=\lceil q^\delta\rceil$ gives $W(lq)\gtrsim q^{-b-(A+2)\delta}$ by the triangle inequality for $d_{lq}$. This beats both bounds by unbounded factors. The qualification on $A$ is relevant. At $A=2$ boundedness of $K$ forces bounded type, so there is no such example. Likewise $r=3$ under the coarse existence hypothesis forces bounded type.

## Checks

Singapore 16:35:23–16:36:05, in-memory python -B, six continued fraction strings, $B=2,2.5,8$, seven degree slots including $B+2$ and $B+4$, five cutoffs, seven radii. All 4,410 cases passed, including checks of the exact restriction for $N=1,m\le B$. The largest ratio of the full to selected supremum was below 6.199. The largest sampled squared ratio in the bound $d_k^{-1}\le(\pi/2)(q/k)d_q^{-1}$ for $k<Q/2$ was below 2.386. The finite check used rational truncations strictly below their final denominator. The selection check used the uncapped multiple $q\lceil y/q\rceil$ even when it passed the next denominator. The proof above separately verifies capping at the next denominator, which ensures the row is in the same closed gap. The argument for irrational rotations is analytic.

A second test specifically checked capping. Three preliminary harness attempts at 16:37:04–16:37:33 exposed an artificial-endpoint issue. A rational cutoff just before its pole may omit the denominator needed for the last half-gap, put a candidate at the pole, or put it beyond an ad hoc half-gap cutoff. For example $1/200,B=2,m=1,N=30.5,X=99.5$ up to row 199 produced a ratio above 69, as row 200 is unavailable. The lemma does not cover a finite right endpoint inside an unfinished gap. The corrected check at 16:37:45.207–16:37:45.665 used only complete gaps through denominators 144, 462 and 717 of 233/377, 13/1201 and 19/1703. It compared each direct maximum through that denominator with the capped selection, for the same parameter grid. All 2,205 passed, including 534 strict capping operations.
