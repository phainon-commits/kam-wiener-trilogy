# Paper I — independent integrated review

Astra, 25 December 2026, Singapore. Started 16:43:00. **Recommendation: send this draft for external mathematical review.** I found no blocking mathematical defect in the integrated proofs. The degree extension is now in the main argument and does not depend on the earlier restricted-degree proof. The scope clarifications below would improve the submitted text. This is an internal audit.

## Scope and version

Read the entry and all eight inputs in their actual order. SHA-256 prefixes at 16:43:44 identify the reviewed files.

| Source | Digest prefix |
|---|---|
| response.tex | e62c5cee8691 |
| introduction.tex | c288501b1475 |
| context.tex | 2e7a6ea0f9b8 |
| coefficients.tex | 989a8fd303f0 |
| iteration.tex | cce035df8a13 |
| localization.tex | 5b6cc92ecd1c |
| radius.tex | 1464c3678c97 |
| examples.tex | 6a200557716d |
| references.tex | b9e9adc6d12a |

The review covers the mathematical chain and internal consistency of the abstract and examples. Context and bibliography were checked for their role in this argument and for internal links only. I did not revalidate the cited literature, priority claims, typesetting or the supplied PDF build. No source was changed.

## Proof interfaces checked

1. **Formal coefficients** (coefficients.tex 9–193). Marking a square-zero label leaves an exact equation for the earlier labels. Both scalar corrections are present. The mixed coefficient is the factorial times the polarization. In the large unmarked-label case every surviving monomial contains that label in a lower-order displacement or derivative, so the tail induction reaches it. The strict input and output tails are tested at a common multiple. Real cosines give the positive-frequency coefficient with one common complex phase. The cubic illustration agrees with the recurrence, including the sign of the first difference.
2. **Iteration** (iteration.tex 23–284). Separation and Parseval give the stated powers. Bilinear integration by parts works for complex data. Both signs in the shift equation have the same linear denominator, and the inverse change evaluates the kick exactly at the old lift. The shift second derivative term has the square-error size times the scaled defect. Translation restores the mean. The shrinking-width recurrence and shell sum close at equality in (E) by summability of shell masses. The parameter disk belongs to a finite prefix. The independent final-shell parameter varies on a common complex neighborhood of the interpolation interval.
3. **All fixed degrees** (localization.tex 11–155, radius.tex 8–54). The tail quantity controls large denominator blocks with a summable exponential loss. Elsewhere the rounded multiple lies between the cutoff and twice the cutoff. Its inverse supplies both the nonmultiple and low-row estimates. Both inverses use the same partition. On low rows one power of the divisor cost is paid by the Fourier derivative identity and the second by the weighted low-row sum. The perturbation of the intermediate multiplier and its scalar correction cost a factor inverse to the cutoff, paying for the second inverse on arbitrary rows. This avoids the invalid negative-power prefix estimate when the degree exceeds the regularity gap. Real interpolation uses reality and the slope bound, while complex interpolation uses the small displacement. The Cauchy estimate on the quotient by amplitude uses the low scales only. Larger scales consume a fixed factor allowed to depend on the prescribed degree.
4. **Real lower certificate** (radius.tex 56–131). In the two-variable disk the carrier amplitude can exceed a constant divided by frequency. Its incremental displacement still has the extra inverse frequency by (E), keeping both signed exponentials bounded on the strip. The slope has the required inverse cutoff bound. Integrating the exact derivative thus bounds the holomorphic quotient in terms of the half-maximizing row. The low step times frequency and carrier step times cutoff are uniformly small. Thus the geometric bound for the remaining terms is small relative to the leading term. The full grid is real and stays in the ball. Small selected rows are separately certified by a fixed real ray. No globally bounded polynomial of order one higher is assumed.
5. **Taylor theorem and converse** (radius.tex 133–241). The best polynomial theorem applies under the Taylor hypotheses, including separate (E) at order one. The Vandermonde argument compares the full polynomial tail to the largest homogeneous tail. Scaling the cutoff by multiples preserves the strict inequality. Splitting the suprema works at the equality row and at order one. Compact directions use uniform summability of projected tails. The fractional little-oh endpoint is excluded correctly. The converse constructs exact analytic forces with zero mean by change of variables and only uses a finite formal recurrence. The final unconditional branch-and-expansion criterion is restricted to orders at least two.
6. **Arithmetic and examples** (examples.tex 1–172). In the first half-gap the nonmultiple bound by the previous denominator suffices. In the second the successor controls the row. The lower estimate for the tail uses a multiple allowed to exceed the successor. Optimizing in the continuous cutoff gives saturation at the regularity gap plus two. The counterexample respects (E) and boundedness of the first coefficient. The bounded-type powers follow under the stated hypotheses. The two logarithmic examples have the same irrationality exponent and the first denominator above the reciprocal radius has comparable logarithm. In the cubic example the gain at balance is two thirds in powers of the preceding denominator, giving 17/5 in powers of the radius. The figure and the impossibility for a single fixed cubic agree. The translation moduli use real cosine pairs and the exact multiplier norm.

## Optional clarifications before circulation

* introduction.tex 136–138. “The coefficients on the full input space need not be bounded” could refer to the continuous approximant. More precise wording is “The untruncated formal coefficients through degree m need not all extend continuously to the full input space.”
* introduction.tex 95–97 and iteration.tex 264–272. Specify “continuous increasing lift” in the uniqueness statement to match the comparison proof and the usual convention for a lift of a circle map. The maximum and the density argument both use continuity.
* examples.tex 71–80. “Under the respective hypotheses” is correct. Repeating the existence assumption for the order-one Taylor formula would prevent an isolated reading of the display with input regularity below three.
* examples.tex 159–172. State that the operator identities use the corresponding boundedness hypotheses. “Every polynomial error” in the last sentence should read “the best polynomial error and the Taylor error” since arbitrary approximants of a linear map can have positive error.
* localization.tex 37–39. “There is a common partition ... for both inverses” makes the existence quantifier explicit.

## Mechanical checks

At 16:43:44.078–16:43:44.236 an in-memory python -B check read the actual entry and inputs. It found 65 distinct labels, 111 resolved references and 14 resolved citation keys with 14 bibliography entries. Exact arithmetic verified 496 mixed monomial tests (degrees 1 through 6 and 12), 2,400 pointwise Taylor-split tests including equality, and 640 checks of the two endpoint values in the saturation formula. All passed on the first run. These finite checks complement the proof review. A first report-writing command failed to parse before execution and was reissued.
Review completed at 16:45:18 Singapore time.
