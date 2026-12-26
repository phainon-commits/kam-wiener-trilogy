# Paper II: Newton correction and Fourier packets

## Lemma newton

The main declaration is `KAM.II.newton_correction` in `KAM/II/RenameStep.lean`. It produces a single updated Fourier sequence (U) on the strip of width (a-sigma). For that sequence the theorem proves zero mean, Wiener membership of (U) and its derivative, the strip error bound quadratic in the initial defect, the size and first-derivative correction bound, real symmetry for real inputs, and the refined prefix cost at every admissible dyadic width. The coefficients and constants in the declaration specify the width and smallness conventions.

- `RenamePrefix` and `RenameCosts` convert the finite prefix sum of reciprocal chord squares into the actual one-division Wiener costs. A dyadic step uses two such division costs and gives (M^2 2^{jb}). The comparison applies to the same Newton trace and the two original inversions.
- `LagPullback`, `LagInverse` and `LagMean` establish the pullback of a periodic holomorphic mode using a primitive with the correct period increment. The zero Fourier mode follows by integration by parts with the old lift derivative. `RenameWave` subtracts that weighted mean before inversion and preserves the difference equations.
- `LagRows` and `LagSeries` compute the nonzero Fourier modes via the same pullback. `KAM.II.lagrange_inverse_disk` in `LagConvergence` establishes the normalized formula on the reduced strip for every complex (|zeta|\le2), with absolute summability in the weighted Wiener norm. The coefficient of degree (p) is (D^{p-1}((1+Du)w^p)/p!) in convolution notation. The zero Fourier coefficient is treated directly, including the order-one weighted mean.
- `RenameTrace` identifies the normalized uncentered update with the recentered strip solution. `RenameNewton.trace_lagrange_step` packages this as `LagrangeStep` for the original trace, so the series computes the update whose defect and cost are bounded in the main theorem.

The Newton declaration uses the strip force and approximation hypotheses of the existing analytic formalization. The packet declarations below apply to general real phases and require no Newton hypotheses.

## Lemma packet

The main declaration is `KAM.II.Packet.phase_residue_bound` in `KAM/II/PacketPhase.lean`. It bounds the sum of the absolute Fourier coefficients of (e^{2\pi i\psi}) at (b+Mn) by `residueConst` times (1+\sqrt{K}/M), for (M>0) and (K\ge0). It assumes two successive real derivatives, continuity of the second derivative, the bound (|\psi''|\le K), and period one for the exponential. The derivative of the phase may be periodic; the proof uses the global curvature bound directly. It also proves summability in each residue class.

- `PacketWindow` uses a polynomial window of mass (16\ell/15). The window and its first derivative vanish at both endpoints. `PacketDecay` applies integration by parts twice and combines the second derivative bound with the unweighted integral bound.
- `PacketCenter` chooses the nearest frequency in the prescribed residue class to the phase derivative at the window center. The true phased integral differs from the demodulated integral by a unit complex number. `PacketWeight` proves the summability and (3/a) bound for the weight ((1+a|n|)^{-2}) by telescoping the positive tail.
- `PacketAverage` averages over the center by Fubini and period one, with comparison on an arbitrary finite set of rows. `PacketPhase` takes (ell=(M+\sqrt K)^{-1}) and lifts the finite-set inequality to the integer series.
- `KAM.II.Packet.residue_of_eval` in `PacketResidue` applies the result to Wiener coefficient data whose real-axis evaluation is the periodic exponential. Fourier recovery identifies each coefficient, and a residue-class equivalence identifies the full progression sum with the residue indicator used by `KAM.II.ResidueBound`.

The packet proof uses a continuously moving window. The nearest carrier can depend on the center because the reindexing is applied to an already finite sum at each center. This avoids a measurable carrier selection hypothesis.
