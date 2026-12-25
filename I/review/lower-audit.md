# Paper I — lower bounds and the polynomial comparison

Astra independent review. Singapore time on 25 December 2026. Scope covers the five specified work files, with the analytic construction read in inverse-step.tex and real-upper.tex. This report concerns the existing results only. A proposed extension to higher approximation degrees is separate.

## Recommendation

The formal criterion, the real lower estimates at each radius, the optimality tests, and the best-polynomial theorem for m≤A=r−s can share one proof. The proof works at the formal endpoint. The n=1 assertion about the **actual** response needs the independent existence hypothesis below. There is no need to repeat either the golden packet computation or its use in response-criterion.tex to prove the arithmetic classification. Those arguments check the normalization in a special case.

Work with real, zero-mean forces and real, zero-mean output, complexifying only for coefficient extraction or analytic estimates. Set
 K_q=q^(s−r)d_q⁻², H_q^(n)=q^(n−1)K_q,
 M_m(t)=sup_q K_q min(1,(tq)^m),
 D_n(t)=sup_q H_q^(n) min(1,tq).
In particular the placement of the exponent in M_m differs from the placement of n in D_n. The two resulting errors agree at first order. For n≥2 they can differ by a power along a subsequence.

### Hypotheses and quantifiers

1. The formal polynomial is defined on trigonometric polynomials for **every** irrational rotation and n≥1. A bounded extension exists exactly for bounded H^(n). No prior existence result for rough kicks is used. If a continuous polynomial jet is asserted only along kicks admitting exact graphs, take any polynomial direction f, normalize its formal truncation h=Id+Σ_{i≤n} λ^i P_i(f), and set F_λ=(Δh)∘h⁻¹. Its mean is zero by ∫Δu (1+u')=0. The inverse is analytic on a smaller fixed strip for this fixed direction. Thus F_λ=λf+O_f(λ^(n+1)) in A^r. A putative continuous jet gives the same coefficients, by successive comparisons on this curve. This also avoids assuming analytic ray solutions at Liouville rotations.
2. For n≥2, bounded H^(n) forces τ=(r−s−n+1)/2≥1, r=s+2τ+n−1≥2τ+1, and A≥n+1. Both actual theorems apply automatically, including n=2,s=0,r=2τ+1. For n=1 the formal test does **not** imply the Newton hypothesis. State the latter separately as d_k≥γ|k|^(−τ₀), τ₀≥1, r≥2τ₀+1. For example at golden rotation, r=2,s=0 satisfies the formal linear test but fails this sufficient existence hypothesis. This example does not prove nonexistence.
3. For E_m the old proof assumes m≥1, A≥m, bounded K and the independent Newton hypothesis. For A=m handle the inner prefix as one block before summing the exterior dyadic annuli. A uniform constant for each inner annulus could give a spurious logarithm. The polynomial may vary with t, and no minimizer is assumed.
4. Bound the constants uniformly over the real input ball at a fixed small t. Constants may depend on the rotation, exponents and order. Fixed-ray Peano approximation is weaker than uniform Peano approximation. The shell bounds with the summable masses a_L give the fixed-ray conclusion, and uniformity on compact sets of directions follows by uniform input tails. They do not imply differentiability in a neighborhood.

## Formal reduction and coefficient normalization

Use independent labels in a commutative square-zero algebra. In the mixed coefficient on n labels, distinguish a largest frequency M. The linearization about the solution on the remaining labels has right side e_k∘h. Its weighted source h'e_k(h) is a derivative, with primitive e_k(h)/(2πik) since k≠0. The exact identity h'J_h(h'w)=D_−(h'Th' D_+ w) uses D_−=I−T⁻¹. The compatibility constant c=−〈(h'Th')⁻¹z〉/〈(h'Th')⁻¹〉 is needed before the second inverse. The normalized answer is h'(w₀−〈h'w₀〉), including the exterior factor. At zero total momentum this construction solves the equation and gives zero output. Simply assigning zero to the inverse at the origin would not establish compatibility.

For each unmarked block of i labels use r_i=2τ+i−1 at output weight zero. A derivative costs at most one extra power on each label, since |Σ k_l|≤i ∏|k_l|. The two marked inverse factors cost (nM)^(2τ)γ⁻² together and the marked exponential costs at most M^(n−1). Products of disjoint blocks use exactly n−1 unmarked labels and γ^(-2(n−1)); no scalar correction takes a third inverse. At positive output weight spend (nM)^s on the marked label. To avoid a circular induction, construct the formal solution on every finite label ring first, by induction and uniqueness. Then prove the kernel estimates by a second induction at fixed τ. The mixed square-free coefficient is n! times the symmetric n-linear form when P_n(f)=B_n(f,…,f).

For the lower bound write ℓ=cos(2πx), g=q^(−r) cos(2πp x), p=q−m and q>2m. For [a^m b] at q, all signs are positive. In the normalized direct recurrence every vertex contributes a negative real inverse Laplacian and its derivative powers contribute powers of i with positive real factors. The common phase is (−1)^(m+1)i^m. The star alone gives
 q^s |[a^m b] û(q)| ≥ q^(s−r) (2πp)^m d₁^(−2m)d_q⁻² / (2^(m+1)m!) ≥ c_m q^m K_q.
This is an ordinary two-variable coefficient. The m! disappears after m forward differences, or after distinguishing the m low labels. Both cosines have norm at most one in the input space. For the formal test take m=n−1, including m=0; finitely many q excluded by q>2m do not affect boundedness. The real polarization bound follows by evaluating the real diagonal polynomial on finite signed sums. There is no need to use complex test forces.

The quantitative coefficient-tail proof in best-polynomial-response/sharp-coefficient-tails.tex is compatible. An unmarked label comparable to M belongs to some lower-order background coefficient in every surviving term. Otherwise both marked momenta have modulus at least M/2. The transfer h_*(M/C)≤C' h_*(M) follows from d_{lq}≤l d_q; taking l strictly larger resolves a strict endpoint. This proof can supply the compactness corollary without introducing finite-information recovery in Paper I.

## Economical common proof of the real lower bounds

Suggested English text for a shared lemma, with the Newton estimates stated earlier in the paper.

> **Lemma (real two-frequency witnesses).** Let m≥1 and assume the hypotheses of the fixed-degree approximation theorem. Choose q with K_q min(1,(tq)^m)≥M_m(t)/2. For q>2m put p=q−m and S(a,b)=u(aℓ+b g). There is a grid of 2(m+1) real points in the input ball on which every polynomial of degree at most m has maximum error at least c t M_m(t). If q≤2m, a grid on the ray through ℓ suffices.
>
> **Proof.** On |a|≤c/q and |b|≤b₀ the exact low lift h_a takes the initial strip into a strip of width O(1/q). The initial defect is −b g∘h_a, of size O(|b|q^−r). Its scaled size is O(|b|q^(2τ₀+1−r)). The inverse update evaluates the old defect at the inverse parameter, so no fixed-width estimate on high derivatives of g is required. Uniform convergence on smaller closed polydisks gives joint holomorphy. The two refined inverses give
>  ‖(S(a,b)−S(a,0))/b‖_s ≤ C M_m(t)(1+(tq)^−m) ≤ 4C K_q,
> with a removable singularity at b=0. The arithmetic majorant is fixed at the real radius t throughout.
>
> Take forward steps h=κ min(t,1/q), k=κt. The mixed difference Δ_{a,h}^m Δ_{b,k} annihilates every polynomial of total degree at most m. Its first surviving coefficient at q contributes at least c h^m k q^m K_q in the weighted norm by the positive-frequency calculation. On radii R_a=c/(2q), R_b=b₀/2 the remaining terms cost at most a constant times this scale times mh/R_a+k/R_b, by Cauchy and geometric summation. Choose κ small enough for absorption and (m+1)κ≤1. Divide by the total absolute weight 2^(m+1). For q≤2m one has M_m(t)≤C t^m. Use the (m+1)st difference of u(aℓ) at spacing t/(m+1), whose leading harmonic m+1 is nonzero. ∎

The two radii in this lemma solve different problems. A complex carrier disk of size c/q would not cover the real step k when tq is large. The zero mean on the complex parameter disk uses the periodic primitive and the bilinear identity ∫u' Δu=0, without conjugating one factor. A jointly holomorphic map follows by uniform Newton iteration there. When comparing to the actual real graph, use contact of ordered translates and irrationality as in the inverse-coordinate proof.

For n≥2 and bounded H^(n), choose q by H_q^(n) min(1,tq)≥D_n(t)/2. When tq≤X for fixed X≥1, pointwise comparison gives tM_n(t)≥t^nD_n(t)/(2X^(n−1)). Thus R_n≥E_n supplies the full bounded range without assuming this q maximizes M_n. For tq>X choose p=q−n+1 and use n−1 low differences and one high difference at the **same** step h=κ∞ t. The degree n Taylor sum has differenced size ≥c h^n H_q^(n), while the true increment costs O(h q^(1−n)H_q^(n)) by the real branch of (1) in radius-modulus.tex. Choose κ∞ first so nκ∞≤1 and then X large, since n≥2. This argument uses only a real low amplitude O(t), even when tq is arbitrarily large. At n=1 the gain (tq)^(1−n) disappears. Instead use the degree-one cutoff approximant and add the omitted linear tail ≤Ct M₁(t), so R₁≍E₁≍tM₁.

The following identity explains why a radius-dependent fit need not match the Taylor error:
 t^n D_n(t) = max{ t M_n(t), t^n sup_{q>1/t} H_q^(n) }.
It follows by separating the modes at tq=1. Combined with sharp-coefficient-tails, it gives R_n(t)≍max{ E_n(t),t^n b_{n,⌊1/t⌋} }. The identity itself needs no new Newton estimate. The sparse cubic example Q_{j+1}≈Q_j² with r=6,s=0 correctly gives E₃/t³≈max(P/L,(L/Q)²), R₃≈t³ and E₃≈t^(17/5) on L=(PQ²)^(1/3). A single fixed polynomial achieving o(t³) there would have to be T₃ on all polynomial directions, hence everywhere by continuity and density.

## Endpoints and simplifications

For 0≤δ≤1, R_n=O(t^(n+δ)) iff sup q^δ H_q^(n)<∞. Test t=1/q for necessity; for sufficiency use min(x,1)≤x^δ. For 0≤δ<1, little-oh is equivalent to q^δ H_q^(n)→0 by separating a finite head from the tail. At δ=1 little-oh is impossible because any fixed low mode contributes a positive multiple of t to D_n. This proof subsumes the classification argument using the Bessel limit. The formal boundedness vs vanishing tests involve all positive integers, equivalently all sufficiently large convergent denominators because the power weights on either side of 1/t decrease on each convergent block. For the old best-polynomial formula this monotonicity uses m≤A.

The special golden construction in real-lower.tex is consistent in its stated n≥3 range. The estimate q^(s+4−2r)=o(q^(−n−δ)) for the exact-force substitution requires r>3. At n=2,s=δ=0 this argument only gives a comparable error; the mixed-difference proof above avoids the issue. For the repeated-divisor display in fixed-order.tex add q≥2, since A_{q−1} at q=1 is undefined; the asymptotic example uses q→∞. Fixed-order.tex's compactness paragraph can replace the ambiguous “on a ball” by “uniformly on some nonempty open ball” in the Baire argument.

## Checks and scope

Singapore time start 16:25:40. Located sources at 16:25:50. SHA-256 prefixes in the order fixed-order, real-lower, radius-modulus, response-criterion, best-polynomial-response were 2181EE8179813FC2, 8B69EB7AF9DE5028, 11213213D7880888, 8676CD0B4755AAA5, 03518E65DAAB34D4. At 16:28:08.536–16:28:09.531 python -B check_coefficients.py completed 64 cases, 4016 exact identities, 207 zero-output checks and 1586 nonzero intermediate constants. Two in-memory negative controls at 16:29:03 omitted respectively the final normalization and the first scalar compatibility term. Both failed the assertions as expected; the former already fails on labels (1,−1). An independent integer check verified 812 mixed monomials through m=14 and positive sign selection for m=1,2,3,4,7 and 2m<q<80. At 16:28:41.289–16:28:49.024 the existing best-polynomial-response/check_polynomial_response.py ran in memory with six real grid cases; the q=13,m=1 example gave relative two-grid difference 4.80·10^−13. Those experiments are consistency checks only, not a computer proof of the infinite-dimensional bounds. No literature search, priority assessment, or compilation of the new paper was performed.

Existing-results review completed at 16:30:23 Singapore time. The independent extension and document checks concluded at 16:33 Singapore time.
