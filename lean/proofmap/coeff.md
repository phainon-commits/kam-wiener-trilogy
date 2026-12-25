# Paper I · §2 coefficient proof map

| Paper step | Lean declaration | Scope |
| --- | --- | --- |
| Pointwise factorization | `KAM.I.Coeff.jacobi_factorization` | For a commutative coefficient ring, the discrete flux equals the weighted Jacobi expression under the pointwise differentiated equation. |
| One marked input | `KAM.I.Coeff.marked_pow`, `marked_eval`, `one_label_extension` | Exact polynomial composition with one square-zero variable, uniformly in the formal truncation order. |
| Iterated independent labels | `KAM.I.Coeff.Jet` and product component identities | Iterated trivial square-zero extensions. The old coefficient survives multiplication by the new label. Two new marked factors multiply to zero. |
| Fourier first differences | `KAM.I.Coeff.diagonal_invertOffZero`, `positive_nonzero`, `negative_nonzero`, `derivative_mean_zero` | Individual difference inverses act on Fourier sequences as projection away from frequency zero. The nonresonance assumption rules out additional zero multipliers. |
| Scalar corrections and inverse | `KAM.I.Coeff.two_inverse_flux` | Derives the mean-zero and weighted flux identities from individual difference-inverse identities and scalar unit witnesses. Fourier-space instantiation is separate. |
| Cubic repeated divisor | `KAM.I.Cubic.repeated_divisor`, `centered_factor`, `odd_factor`, `cancel_one_repeated_factor` | Six labelled root contributions, with zero-momentum projection, and exact rational factors in the shifted phase. `phaseWeight_unit` identifies the rational phase with the inverse squared chord. |
| Positive frequencies | `KAM.I.Coeff.target_forces_positive`, `Packet.derivative_count`, `Packet.common_phase`, `Packet.norm_sum_ge_star`, `Packet.positiveTreeSum_ge_star` | Positive-sign selection, general-order common phase and the high-root star lower bound in a finite tree model. The enumerator contains every valid supported tree at the prescribed degree and output, with exactly one high label when (p>1). |
| Momentum and exponents | `KAM.I.Coeff.momentum_le_size`, `marked_momentum_lower`, `unmarked_large`, `derivative_exponent_room` | Gives the momentum upper bound, the two cases in marking the largest frequency, and the exponent room for differentiating a proper subblock. |
| Tail rescaling | `KAM.I.Coeff.star_tail_indices`, `divisor_multiple_le`, `kernelWeight_multiple` | Places the carrier and output past the cutoff and compares the weighted inverse-square divisor at a multiple. |

Remaining work includes connecting the finite tree model to the mixed coefficient of the full Fourier recurrence, instantiating the mean and difference identities in the iterated Fourier coefficient ring, deriving formal existence and uniqueness, and proving both uniformly weighted kernel estimates and their norm-tail consequences. The rational phase identities also need the analytic link to the rotation-dependent asymptotic statements. Each module should be included in a release after kernel compilation of the current source.


The Lean axiom audit on eleven core statements reported only propext, Classical.choice, and Quot.sound, or subsets. The audit covered the exact Jacobi factorization, one-label expansion, two-inverse flux, individual Fourier inverse, cubic coefficient, one-factor cancellation, unit-circle phase, positive tree completeness, unique high node, output-norm lower bound, and divisor weight scaling.
