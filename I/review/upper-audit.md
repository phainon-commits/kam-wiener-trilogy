# Paper I – upper bounds and analytic continuation

Independent audit by Astra / fixed_audit25, with the plan discussed with lead Astra. Lead Astra decides acceptance. Work began 2026-12-25 at 16:25:32 Singapore time. Evidence comes from the files in E:\Codex\2026-12-12\kam-wiener\work. The initial directory inventory at 16:25:45 located the five mathematical sources. The separate upper-lemmas.tex contains an English replacement proof and an optional first-order extension. No source manuscript has been edited.

## Decision

The inverse-coordinate argument closes for the claimed $n\ge2$ under $H_*<\infty$, including the equality $r=2\tau+1$ permitted at $s=0,n=2$. I found no infinite-dimensional obstruction after spelling out the strip and summation steps below. The right object is the normalized horizontal displacement of a real degree-one lift. The result concerns an expansion at zero. Uniform Fréchet differentiability on a neighborhood, analytic dependence on an infinite-dimensional complex ball, optimal regularity for arbitrary invariant circles, and minimal smoothness for existence alone would require additional arguments.

The positive result needs zero mean, irrationality, small real $A^r$ norm and $r\ge2\tau_0+1$ for some exponent with $d_k\ge\gamma |k|^{-\tau_0}$. These are sufficient assumptions for this proof. Bounded $H_k=k^{s+n-1-r}d_k^{-2}$ gives such an exponent $\tau=(r-s-n+1)/2\ge1$ for $n\ge2$. It additionally yields the radius estimate in $A^s$. The old additive update in real-upper.tex requires more regularity. Keep its spacing and shell argument but replace its entire Newton step by the inverse-coordinate one. The latter needs only a polynomial kick at each finite stage. The terms involving a uniform bound on $F''$ then disappear.

## Checks and suggested closure

1. **Linear equation.** With $A=h'$, $a=A\,T_+ A$ the flux identity is
   \[
   A\,J(Aw)=D^-(aD^+w)+Aw E',\qquad E=\Delta u-F(h).
   \]
   Away from an exact solution solve the flux equation only. For a source $g$ at an exact lift, removal of the mean of $Ag$ solves $Jv=g-\langle Ag\rangle/A$. The gauge $\langle v\rangle=0$ fixes the right kernel, but does not remove the range obstruction. For $g=1$ the equation is impossible even at $h=x$. For a physical direction $G(h)$ of zero-mean kick $G$, compatibility follows from its periodic primitive. For the defect use $\int u'\Delta u=0$ by symmetry and periodic integration, with a bilinear integral on complex strips. In constructing the update the mean of $a^{-1}z$ needs its scalar correction before the second inverse. The final constant in $w$ uses $A$ as weight. This rules out an incorrect sign in $D^-=I-T_-$ and a mistaken unweighted projection.

2. **Composition and shift.** On a smaller strip solve $\phi=x+w(\phi)$, which is the inverse of $x-w(x)$. The error cancellation depends on evaluating $F(h(\phi(x)))$ at the same parameter. The two shifted discrepancies $b_\pm$ cost $e\sigma^{-\tau_0}$, using $D^+w$ directly. Extract the common factor $1-w'(y)$ before summation. Treating $w'(y\pm\omega)$ as unrelated would lose a power. The cubic remainder $e^3\sigma^{-4\tau_0-2}$ is absorbed by $e\sigma^{-2\tau_0-1}\ll1$. For normalization translate the argument by $-m$, not the range of the lift. The displacement norm and $|m|$ are each bounded by $C\|w\|$ using contraction on a smaller strip. This gives the same two refined inverse factors even if $D(t)\to0$. It avoids a possible loss from estimating the shift by a coarse quadratic bound alone. If a separate first variation is desired, the gauge improves $|m|$ to $O(e^2\sigma^{-4\tau_0-1})$ by Wiener Taylor expansion. At an exact background starting a single step with kick change $bG$ the same bound controls the difference from $bJ^{-1}G(h)$ after summing later corrections. This statement uses analytic strips with a fixed reserve of width comparable to $\sigma$.

3. **Dyadic induction.** Fix the evaluation width constant first, obtain a total displacement constant using that width, and only then choose the disk radius coefficient. At completion of shell $L$ use $\beta/L$, equal to the next starting width. Decrease the allowed slope of the initial data if necessary to provide a fixed margin for all partial Newton sums. Reality keeps the lift inside the evaluation strip for a fixed real interval. For the complex disk of radius $c/L$ use cumulative displacement $O(|\lambda|)$. The radii decrease, and the constructions agree on the real overlap. In bounding the correction sum retain $Z_0$ in $Z_j\le Z_0 2^{1-2^j}$ to preserve $a_L$. No holomorphic limit of shrinking parameter disks is used.

4. **Passage to the full force and uniqueness.** Coarse shell increments in $A^{r-2\tau_0}$ are bounded by $C|\lambda|a_L$, with $\sum a_L\le1$. Hence there is absolute convergence in this space, including $A^1$ at equality. Uniform convergence of the kicks and lifts passes the equation to the limit. There is no assumption that unrestricted composition is bounded in the same Wiener norm. The resulting lift has slope bounded away from zero. Translate it in its argument until it touches another continuous degree-one lift from above. Equal forcing at the contact forces equal values at both neighbors, so the whole dense orbit agrees. Both normalizations force a zero shift. This even allows the second candidate to lack monotonicity. The induced graph has vertical coordinate $h(x)-h(x-\omega)$. This comparison proves uniqueness in the stated lifted equation, without an assumption of small slope on the competitor.

5. **Power coefficients.** On polynomial prefixes the analytic equation fixes each coefficient at nonzero output and mean normalization fixes its constant. The formal recurrence must itself be justified, including its zero-mode compatibility, before invoking a bounded extension. The labelled Jacobi induction in fixed-order.tex supplies this. For $m\le n$ the exponent in its bound is $s+2\tau+m-1\le r$. The coefficient of the increment is a difference of the two prefix polynomials, so the infinite sum telescopes and converges by continuity. An alternative independent sufficiency proof uses the bound $C_m a_LL^{m-n}$ from Cauchy without the refinement on every polynomial direction, followed by polarization and density. This works for $n\ge2$ under the test. It gives no sharp dependence on $\gamma$.

6. **Two-sided estimate at a radius.** For a fixed $t$ use the refined spacing estimate on differences of indices and on the distance to zero. Both inverse norms have bound $C D(t)^{1/2}\sigma^{-\tau}(1+\sigma/t)^{1/2}$. This is an estimate of the same update, with the coarse bound proving convergence on all the required disks. It is valid even where $|\lambda|>t$ in a Cauchy circle. The low-shell tail at $\lambda=t$ costs $C a_Lt^nD(t)(1+tL)$. On high shells the exponents $1-n$ and $m-n$ are nonpositive. The estimates sum without logarithms. Fixed-direction Peano at the endpoint requires applying dominated convergence to the unrefined bound shell by shell, since the supremum $D(t)$ need not tend to zero. If $H_q$ has positive limsup, high frequencies retain a fixed lower bound for $D(t)$ at every small radius. A uniform order-$n$ Peano claim there would contradict the two-sided estimate.

7. **Lower-bound interface.** For the real mixed differences in radius-modulus.tex use the same low and high solution as the global branch by the contact argument. For the complex coefficient comparison only a local analytic solution is needed, since its Taylor recurrence is unique. Starting from the analytic low lift for $a\ell$ permits $|a|\le c/q$ and $|b|\le c$ complex independently for the high kick $bq^{-r}\cos(2\pi p x)$, $p=q-O(1)>0$. Only $|a|$ is needed to control the initial image width. The scaled defect is $O(|b|q^{2\tau_0+1-r})$, and the update does not evaluate a new force derivative. For $n\ge2$ the smaller double disk in the source is sufficient. The large-$tq$ comparison uses $x^{1-n}$, so it must not be applied unchanged to $n=1$. The optional last subsection of upper-lemmas.tex treats $n=1$ by a rectangular mixed difference with the two distinct radii. It needs $H_*<\infty$ and some exponent satisfying $r\ge2\tau_0+1$. The latter is automatic when $s\ge1$. I make no assertion for $n=1$ under $H_*<\infty$ alone when $s<1$.

8. **Arithmetic consequences.** Given both radius bounds, $t=1/q$ proves necessity of boundedness or decay of $q^\delta H_q$. For sufficiency use $H_q\min(tq,1)/t^\delta=q^\delta H_q\min(tq,1)/(tq)^\delta$. The second factor is at most one for $0\le\delta\le1$, and tends to zero for every fixed $q$ if $\delta<1$. Split into a finite prefix and its complement. At $\delta=1$ the term $q=1$ excludes little-$o$. This avoids separate Bessel arguments and a second improved-inverse construction. If a continuous jet were asserted where $H_*=\infty$, take the formal finite lift truncation on a fixed polynomial ray. Its inverse exists on a fixed smaller strip for a sufficiently small parameter. Its realized kick is zero mean by integration against the derivative of the lift and equals the ray up to $O(\lambda^{n+1})$ in $A^r$. Thus the jet agrees on polynomial inputs with the formal coefficients. The star test at $q$ contradicts boundedness. This reasoning needs no analytic existence theorem on arbitrary polynomial rays for a Liouville rotation.

## Verification record

Source SHA256 prefixes, in the order inverse-step.tex, real-upper.tex, radius-modulus.tex, response-criterion.tex, fixed-order.tex, check_inverse_step.py, were FD877EADF1E1, AE9ABEAEA098, 11213213D788, 8676CD0B4755, 2181EE817981, F8F838D6F213. The English supplement hash begins EDC844809340.

- 16:26:27.623–16:26:28.016, Python -B check_inverse_step.py, four real steps at the golden rotation. Three ratios of the old to halved-step residual were 4.01324, 4.00662, 4.00331, all in the expected range.
- 16:27:02.144–16:27:02.627, Python -B in memory using the same Fourier grid, with an independent forward flux applied to the computed solution. A compatible physical cosine gave maximum residual $3.54\,10^{-14}$ or less. An incompatible constant gave projected residual below $6\,10^{-15}$ and original residual $1.0000000000000053$. The test below is run from work.
- 16:28:33.739–16:28:33.868, Python -B static delimiter and environment check on upper-lemmas.tex passed, and all three negative controls failed as expected (open brace, open math shift, mismatched proof end). No full TeX compilation, computer proof, external literature review, novelty check or test of the assembled paper was performed. The Fourier experiment checks the step and its range obstruction only. All infinite-dimensional bounds and the optional extension are analytical arguments. No failed run or rework occurred in this audit.

```python
import runpy, contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    z=runpy.run_path('check_inverse_step.py')
N,xs,hp,ai,solve,ks,fft,omega,cmath = [z[k] for k in 'N xs hp ai solve ks fft omega cmath'.split()]
tau=z['tau']
def avg(a): return sum(a)/N
def D(a,back):
    return [v.real for v in fft([c*(1-cmath.exp(-1j*tau*k*omega) if back else cmath.exp(1j*tau*k*omega)-1) for k,c in zip(ks,fft(a))],True)]
def flux(w):
    return D([b/a for b,a in zip(D(w,False),ai)],True)
def test(y,compatible):
    H=[hp(x) for x in xs]
    S=[a*b for a,b in zip(H,y)]
    F=solve(S,True)
    c=-avg([a*b for a,b in zip(ai,F)])/avg(ai)
    w=solve([a*(b+c) for a,b in zip(ai,F)],False)
    m=avg([a*b for a,b in zip(H,w)])
    w=[a-m for a in w]
    out=flux(w)
    err=max(abs(x-y+avg(S)) for x,y in zip(out,S))
    plain=max(abs(x-y) for x,y in zip(out,S))
    assert err<1e-10 and abs(avg([a*b for a,b in zip(w,H)]))<1e-12
    assert (plain<1e-10 if compatible else plain>0.9)
    print('weighted mean, projected residual, plain residual:',avg(S),err,plain)
test([z['g'](z['h'](x)) for x in xs],True)
test([1]*N,False)
```

Audit closed 2026-12-25T16:29:54.5946542+08:00
