# One irrational with two recovery laws

The entry point is `History.thm_cubic` in [PaperCubic](../KAM/III/PaperCubic.lean). Its first two existential variables are the rotation and its irrationality proof. All the denominators, the linear tail, the one-pair risks and the unrestricted risks are inside those quantifiers.

## Identical final scales

[PairCubicGeometry](../KAM/III/PairCubicGeometry.lean) constructs a continued fraction in which even blocks are quiet and odd blocks are amplified. Both satisfy

$$
 P=U^2+V,\qquad Q=\lfloor P^{18/25}\rfloor P+U.
$$

The consecutive denominators have indices $u-1,u,u+1,u+2$. A digit with index $i$ advances from $q_i$ to $q_{i+1}$. The two digit identities in `thm_cubic` identify the initial digit and every following digit with the integer part of the corresponding continued-fraction tail. Comparing the two recurrences and cancelling the positive denominator gives the latter identity. Each terminal string of ones ends at $i=u-1$. Its length is eventually at least $(\mu/2)\log U$, and $V/U$ tends to $1/\varphi$. These statements hold for the whole sequence, so they also hold on each parity subsequence.

[PairCubicCutoff](../KAM/III/PairCubicCutoff.lean) implements $N+1=\lfloor P^\alpha+1/2\rfloor$ and $t=P^{-0.004}$. The scale comparison in [PairCubicLaw](../KAM/III/PairCubicLaw.lean) uses the actual supremum $\rho_N$ over unobserved Fourier indices. The exponent is computed in [PairCubicExponents](../KAM/III/PairCubicExponents.lean).

$$
 t\rho_N\asymp P^{-5.1812},\qquad
 \delta_*=\frac{\alpha-1.505-0.004}{2}=\frac{3911}{1402000}>0.
$$

[PairCubicMain](../KAM/III/PairCubicMain.lean) supplies the one-pair comparison and the upper bound at the amplified scale. The two missing directions of comparison require different estimates on the physical lift.

## Quiet blocks

The earlier large denominators enter the bounds before the last pair. [PairQuietModel](../KAM/III/PairQuietModel.lean) constructs the coordinate change for this history. [PairQuietOffSixth](../KAM/III/PairQuietOffSixth.lean) and [PairQuietSeven](../KAM/III/PairQuietSeven.lean) recover the derivatives needed in the lattice estimates. [PairQuietCellActual](../KAM/III/PairQuietCellActual.lean) supplies actual cell data for that reduction.

[PairQuietComplete](../KAM/III/PairQuietComplete.lean) uses the label separation and the signed interval bound for the quiet subsequence. These facts allow the single-pair result [RationalSignedPair](../KAM/III/RationalSignedPair.lean) to be used here. In particular the proof does not assume that the whole alternating continued fraction has only the two exceptional digits of an ordinary sparse pair. [PairQuietFinal](../KAM/III/PairQuietFinal.lean) returns to the genuine carrier and the projected Fourier mass.

## Amplified blocks

1. [PairLoudFinalRounding](../KAM/III/PairLoudFinalRounding.lean) chooses integer frequencies with the required divisibilities and tracks the rounding discrepancy. [PairLoudBlockLift](../KAM/III/PairLoudBlockLift.lean) puts the carrier strictly beyond the observations and before $Q$.
2. The construction permits four choices of two switches. [PairLoudExactPhase](../KAM/III/PairLoudExactPhase.lean) identifies their phases on the physical cells. [PairLoudForceFinal](../KAM/III/PairLoudForceFinal.lean) bounds the real force for **every** switch choice by $t/2$ in the prescribed norm and proves the lift equation.
3. [PairLoudMassFinal](../KAM/III/PairLoudMassFinal.lean) chooses **one** switch setting and a finite set of rows with total mass at least $mP^{\delta_*}$ for a uniform $m>0$. This choice is common to all rows. The rows are multiples of $P$ and satisfy $|n-L|\le L/10$.
4. [PairLoudCertificate](../KAM/III/PairLoudCertificate.lean) normalizes the lift and then passes from the constructed force to its observed prefix. A bound for the full-force truncation error pays for all the affected coefficients. In the notation of `clipping_budget` the loss is at most $156\pi M P^{-2}$, which eventually leaves at least half the lower bound.

[PairCubicComplete](../KAM/III/PairCubicComplete.lean) applies both certificates at the same rotation. The resulting comparison is uniform along each of the two subsequences.

| Quantity divided by $t\rho_N$ | Even blocks | Odd blocks |
|---|---|---|
| Minimax risk with one observed pair | $\asymp 1$ | $\asymp 1$ |
| Unrestricted minimax risk | $\asymp 1$ | $\asymp P^{\delta_*}$ |
| Error from omitting the unobserved force | $\asymp 1$ | $\asymp P^{\delta_*}$ |

The one-pair restriction is on the observed coefficients of the force. The unobserved tail remains free within the norm budget.
