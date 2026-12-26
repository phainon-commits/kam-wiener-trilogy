# Arithmetic recovery in Paper II

All declarations below are in `KAM.II`. The variables in the risk functions are coefficients in the isometric chart of the real mean-zero Wiener space. In particular, a conjugate pair costs its full two-sided norm. The cutoff is N and the first unobserved positive index is N+1.

## Two inverse operators

`lem_transfer` concludes the five scalar inequalities in the coarse and fine estimates. Its two real columns have phases 1 and i. The combination in `Transfer.actualComplex` gives the normalized positive complex column. The minus sign in the multiplier follows from the conjugate divisors in `Transfer.shiftTerm_formula`. It also holds at index zero by totalized inversion. The source is the product of the derivative of the lift and the carrier. The two values of `fine` in `Transfer.band_formula` keep the whole central band or just its multiples of P.

`Window.transfer_special` takes the supremum of actual residue sums. `Transfer.normalized_size` converts the output charge into the weighted norm of the normalized column. In `Transfer.Estimates` the letters A, D, E, H denote fixed comparison coefficients. The error terms use Ht for the slope bound. The constants and the small radius are chosen before the rotation, cutoff, carrier and observed input.

## Single-mode tests and projection

`pure_laws` links the derivative and reverse Fourier identities for an actual one-pair background to a finite average over carriers. The reverse constraint makes a row i divisible by P select carriers of the form i−qn. Thus gcd(q,P) divides every selected carrier. `Pick.average` counts rows and admissible carriers separately. This is the source of the factor gcd(q,P)/P. `Pick.row` controls the discarded indices using the derivative energy. The reverse test uses half the available radius and leaves half for the hidden direction.

`Window.base_sparse` deals with the change at P=N. When P is observed, the first and last convergents give the required lower bound. When P is beyond the observations, growth of the last weight and the gain estimate charge the entire extra term to the linear tail. `th_proj` works for every filter containing the one-pair inputs. `th_proj_sparse` specializes the same constants to the unrestricted input and to all positive finite sparsities. The projection supremum includes the baseline and all integers N<L≤Q.

## Two arithmetic lists

`th_gcd` combines the estimates for one prescribed positive mode, a freely chosen single mode, all observations and the high-regularity regime. `ComparisonAt` records both outer inequalities and the ordering of the two risks. Its arguments are the envelopes before multiplication by t. The cutoffs, carriers, mode and rotation are chosen after the constants and the radius.

The first comparison in `ArithmeticBounds` for a list uses `gcd_reduction` *inside* the envelope. This distinction is needed because the remainder is paid for by the linear tail. The second uses the direct comparison `GcdReduce.curvature_list`. It is convenient to put the modulus equal to zero in this second list, since gcd(q,0)=q. Both use the strict list. `GcdReduce.prune` proves that a repeated initial denominator can be dropped without any loss. The empty first maximum at N=0 has one zero entry, as shown in `GcdReduce.at_zero`.

## Individual rotations

`uniform_estimate` gives a common sandwich for all rotations with the prescribed parameters. `fixed_estimate` works for every observation filter that contains all one-pair inputs. `th_fixed` specializes it to the two actual unrestricted risks. The crossover in `Fixed.cross` uses the strict future supremum in `Fixed.star`. The proof of necessity uses an interior test cutoff and a single common positive radius. `Fixed.test_strict` and `Fixed.smooth_strict` show why a possible repeated first denominator has no effect on either boundedness criterion. The sufficient direction has the additional hypothesis τ≤2 or r≥2τ+2 from the paper.
