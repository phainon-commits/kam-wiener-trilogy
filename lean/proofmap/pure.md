# Paper II: a genuine one-frequency background

## The true lift and upper residue mass

`KAM.II.Pure.uniform_restart` chooses its constants before the rotation. It solves the rescaled equation with rotation (q\omega) on the fixed-width strip (1/2) and starts Newton's iteration at the observed linear response of amplitude (a=m q W_q). The exact residual at this point is the change in the forcing between the identity and the linear-response lift. The strip derivative bounds give a defect at most a constant times (m q^{1-r}a). The rescaled two-division cost is bounded by a constant times (q^{2\tau}), and (q^{2\tau+1-r}\le1) yields the relative error (O(ma)). This isolates the divisor at (q) in the leading term.

`Pure.scaled_real_solution` proves that scaling back preserves the real equation, degree one and zero mean. `Pure.actual_pure_lift` identifies this scaled lift with the actual response through uniqueness. `Pure.scaled_carrier_row` proves both the exact support (i=L+jq) and the Fourier coefficient on that support. This result uses integration over a whole period and a shift by (1/q) to discard the other rows. The latter shift multiplies a nonadmissible Fourier coefficient by a root of unity unequal to one.

`KAM.II.Pure.qmass_uniform` bounds the actual residue mass with constants fixed before introducing `Assumptions ω τ γ r s`. `Pure.progression_bound` accounts for the modulus (P/\gcd(P,q)) of the compressed rows. The proof includes the case where the prescribed residue has no such compressed rows. The packet estimate applies to the rescaled phase via its real-axis second derivative, bounded by a constant times (mL W_q). The concrete constant and positive radius can be combined with independently proved lower constants.

## Correct inverse and change of variables

`Pure.inverse_profile` constructs the inverse by the Wiener contraction on a smaller fixed strip. It bounds the inverse displacement itself by (O(a)) and its difference from the opposite-signed fundamental cosine by (O(ma)), and gives the actual real right inverse. `Pure.reverse_pullback` applies real-variable substitution to complex integrals and uses the degree-one period relation for both the forward and inverse lifts. `Pure.reverse_row` combines that identity with the derivative-weighted Fourier coefficient. Its exact result is (L B_i(L)=i,\widehat{e(Lh)}(i)), with the inverse phase coefficient at ((i-L)/q) on the (q)-lattice and zero off the lattice.

## Full reverse Fourier mass

The lower calculation uses the inverse curvature on the fixed arc ([0,1/6]). The fundamental cosine is bounded below there by (1/2), and the fixed-strip relative error controls the second derivative by losing two fixed sub-strips. On this arc the normalized reverse phase has second derivative at least (miW_q). `Pure.phase_arc` integrates by parts using (p/(p^2+\mu^2)), with (p) the phase derivative after subtracting a linear frequency and (mu=\sqrt{miW_q}). Both derivative and remainder integrals are bounded by a multiple of (1/\mu) via the primitive (arctan(p/\mu)). `Pure.arc_mass` then pairs the Fourier expansion against its own conjugate on the arc. The integral of the squared modulus equals the length of the arc, and every arc Fourier coefficient is (O(1/\mu)). This gives a global absolute mass lower bound without a cutoff Fourier norm.

The downstream interface is `KAM.II.Pure.reverse_mass_common`. It returns the reverse phase and its derivative, the periodicity and derivative bound used by the tail estimate, the summability and global mass lower bound, and the exact reverse row relation for every natural carrier. Integer cutoff, tail subtraction and carrier averaging are handled by the downstream arithmetic proof.
