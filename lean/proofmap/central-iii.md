# The progression estimate and the three cutoff ranges

[PaperCentral](../KAM/III/PaperCentral.lean) connects the estimate of one projected Fourier column to recovery from arbitrary initial Fourier data. The same `SparsePairs` witness occurs in the projection lemma and the all-cutoff theorem.

## What is being bounded

[CentralBase](../KAM/III/CentralBase.lean) takes the sum of absolute Fourier coefficients on

$$
  P\mid n,\qquad |n-L|\le L/4.
$$

The phase is the genuine normalized lift for a force $G$ satisfying $\Pi_LG=G$. The bound in `CentralLaw` is

$$
  1+C(1+L/k_*)P^{-c_0},\qquad P\le L\le L_*.
$$

The constants and the starting block are chosen before the carrier and the force. The all-pair version `lem_paper_central_all` in [PaperCentral](../KAM/III/PaperCentral.lean) includes the earlier blocks. For each one, the carrier has modulus one on the real axis, so every coefficient has modulus at most one. There are at most $2L+1$ rows. Adding
$$
  \sum_{j<J}(2L_*(P_j)+1)P_j^{c_0}
$$
to the late-block constant covers all $j<J$ with one constant. The restriction to $|n-L|\le L/10$ in `CentralThin` follows by inclusion of the rows. The proof of the recovery bound only needs this smaller band.

## Keeping the coefficient one

[CellUniform](../KAM/III/CellUniform.lean) splits at $P^{1.505-b_0}$. The argument for smaller $L$ acts directly on the physical lift. In the upper range, truncation of the force at $\lfloor P^{0.71}\rfloor$ costs at most a constant times $P^{-0.0365}$. The proof then separates the low-curvature part from the remaining curvature layers.

* [FlowFast](../KAM/III/FlowFast.lean) keeps the slow lift, the fast periodic substitution, the transmitted correction and the direct correction. The two angular derivatives of the transmitted correction have different bounds. The direct correction has an additional estimate on shifts close to a short rotation orbit. These bounds enter different steps of the correlation estimate.
* [PositiveWindow](../KAM/III/PositiveWindow.lean) averages the frozen phase against a positive window of integral one. [PositiveBessel](../KAM/III/PositiveBessel.lean) and [PositiveSampling](../KAM/III/PositiveSampling.lean) estimate the error. The normalization gives the leading one. [Positive](../KAM/III/Positive.lean) gives the physical specializations.
* [CellJoint](../KAM/III/CellJoint.lean) accounts for the larger curvatures. The zero lag, positive lags and far shifts have separate estimates. After recombination the only input required by [CellConclusion](../KAM/III/CellConclusion.lean) is the uniform positive near-shift bound `NearLaw` of [CellBoundary](../KAM/III/CellBoundary.lean). Its `SlowSource` condition identifies the slow coordinate with the actual Fourier prefix at $\lfloor P^{0.49999}\rfloor$.

## Signed correlations on a grid

The important placement of the absolute value can be checked in [RationalArcKernel](../KAM/III/RationalArcKernel.lean) and [RationalPlanGroups](../KAM/III/RationalPlanGroups.lean). The change $z=Uu$ contributes $1/U$. The absolute value is outside the integral while the oscillatory cutoffs are inserted.

1. [RationalBrightInitial](../KAM/III/RationalBrightInitial.lean) and [RationalBrightSecond](../KAM/III/RationalBrightSecond.lean) impose widths $P^{-0.19}$ and $P^{-0.27}$. [RationalBrightTransport](../KAM/III/RationalBrightTransport.lean) controls removal of the transmitted phase after the first restriction. The direct phase survives.
2. [RationalLabels](../KAM/III/RationalLabels.lean) and [RationalMultiplicity](../KAM/III/RationalMultiplicity.lean) bound the number and total multiplicity of reduced rational labels. A label is shared by several lags. The reduced denominator constrains which lags can contribute.
3. [RationalBrightFineTotal](../KAM/III/RationalBrightFineTotal.lean) sums the fine insertion error on the same normalized mesh. [RationalRegularGroupExact](../KAM/III/RationalRegularGroupExact.lean) clips the right endpoint so that the shifted node stays in the same block and class. [RationalRegularAverage](../KAM/III/RationalRegularAverage.lean) counts the resulting disjoint intervals.
4. On these intervals, [the rotation estimate](rotation-iii.md) and [variation of the cutoff](variation-iii.md) permit differencing along near returns. [SignedFinePhysical](../KAM/III/SignedFinePhysical.lean) supplies the estimate for the actual fine mask. [RationalBrightPointwise](../KAM/III/RationalBrightPointwise.lean) and [RationalBrightRemainder](../KAM/III/RationalBrightRemainder.lean) include exceptional nodes, short lags and the remaining denominators.
5. [RationalSignedPair](../KAM/III/RationalSignedPair.lean) combines the insertion costs and the signed interval bound for a single pair. [RationalNearLaw](../KAM/III/RationalNearLaw.lean) supplies the arithmetic and interval hypotheses for the given sparse pairs. The [quiet subsequence](histories-iii.md) supplies its own hypotheses for this same single-pair theorem.

## From one column to the error

[PairConstruct](../KAM/III/PairConstruct.lean) gives existence of the infinite delayed sequence. In [PairBase](../KAM/III/PairBase.lean), digit $i$ takes $q_i$ to $q_{i+1}$. The repeated initial one is harmless because it has the same denominator and a weakly smaller successor. [PaperEnvelope](../KAM/III/PaperEnvelope.lean) proves equality of the suprema including the square-root factor.

Allowing reconstructions in the entire complex Wiener space gives the same minimax error. [RecoveryComplex](../KAM/II/RecoveryComplex.lean) proves equality of the sets of attainable error bounds by projecting the output contractively to the real mean-zero space.

For $k=N+1$, [PairMain](../KAM/III/PairMain.lean) controls the unrestricted error above and the one-observed-pair class below. The first term of the chain uses the true linear tail from [PairEnvelopeLinear](../KAM/III/PairEnvelopeLinear.lean). The three formulas and their endpoint conventions can be checked independently of the analytic estimates.

| Range | Lean declaration in `SparsePairs` | Comparison with the profile $F$ |
|---|---|---|
| $U\le k\le P$ | [first_range](../KAM/III/PairRanges.lean) | $F\le\mathcal E\le4F$ |
| $P\le k\le Q$ | [second_range](../KAM/III/PairSecond.lean) | $F\le\mathcal E\le\max(4,2^r)F$ |
| $Q\le k\le U'$ | [third_range](../KAM/III/PairThird.lean) | $F/4\le\mathcal E\le8F$ |

All three comparisons apply for $0\le t\le1/4$. The last range uses an integer cutoff, as in the observation problem. For the leading constant in the second range, see [the transition proof](transition-iii.md).
