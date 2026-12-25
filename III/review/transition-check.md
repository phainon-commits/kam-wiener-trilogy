# Independent finite-radius transition check

Sol implemented the companion calculation for Astra’s review of Paper III. From the paper folder run:

    python -B reproduction/check_transition.py

The script uses only the standard library and emits its results to stdout. Keep Python optimization disabled. It does not read any manuscript or external file.

## Exact arithmetic

- Rational bounds on the positive root of \(\tau^2+\tau=1\) and Machin’s formula with alternating series bounds enclose the weight, threshold, and opening coefficient. The strict enclosures are \(6.85410196<W<6.85410197\), \(27.41598781<T_c<27.41598783\), and \(0.3078575<a_1^2/(4D_1)<0.3078577\). The narrow bounds printed as decimal diagnostics are rounded for display. The comparisons use outward rational bounds.
- The direct weight sum over \([-32,32]\), with decreasing-function integral tails in both directions, gives \(R_1^2<7.350156\) and total weight \(<11.364451\). The shorter integral bounds printed in the manuscript independently imply \(R_1<3\) and total weight \(<12\). The exact checks also verify strict concavity using the manuscript’s bound of 12, exclusion of harmonics \(n\ge2\) using \(s=7.01>7\), and the amplitude ceiling \(z<.35\) using the separate hypothesis \(\mathcal K<7.241\).
- The large-\(T\) degree choice equates the phase approximation error and budget cost at exponent \(300/901\). At \(T=P^{.0001}\) this yields decay power \(3/90100\), exceeding \(c_0=0.0000002\). The small-\(T\) upper calculation checks \(t\lesssim P^{-.1499}\), the third derivative power \(.8451\), the short-window loss power \(-.009\), and the high-frequency tail and integrated Jacobi bounds with respective powers \(-.00491\) and \(-.1498\). The off-lattice, higher-multiple, off-center and convolution estimates have powers \(-.4369\), \(-.00591\), \(-.11384\) and \(-.0008\), respectively. An additive budget error with power \(-.0005\) is larger than \(T\) at \(T=P^{-1}\), so this check distinguishes absolute phase accuracy and the relative physical cost estimate.

- The lower construction’s arithmetic checks include the linear and zero-background remainder powers, the large-(T) polynomial witness, the negative shift force power below (-.1548), and its tail above (M_0) below (-8). Fifteen negative-shift examples verify (Qle L<Q+D) and the exact phase identity in cycles on the sawtooth’s linear interval. Replacing the ceiling by a floor can put (L<Q). The original balance parameters give (Tasymp P^{.146}).

## Scalar diagnostic

The numerical diagnostic uses the defining Bessel series with differentiation via adjacent orders, bisects the stationary equation, compares each result against a separate 101-point grid, and checks signed Fourier coefficients at orders \(-5,\ldots,5\) via 128 equally spaced quadrature points. Eight samples cover both sides of the threshold and the endpoint \(40\). At \(T=30,35,40\), the maximizing amplitudes are approximately \(0.034436156186,\ 0.089114893643,\ 0.131939451426\), respectively. At \(T=T_c(1+10^{-4})\) the opening coefficient from the computed profile agrees with the quadratic coefficient to \(10^{-3}\). Doubling the coefficient fails that comparison. Dividing the physical budget penalty by two makes the initial slope positive already at \(T=20\), where the correct slope is negative. Grid, quadrature and root comparisons are floating-point diagnostics. The theorem’s all-\(T\) scalar reduction uses the analytic first variation and strict concavity.

The first execution failed on an incorrect trial enclosure for \(T_c\). The exact formula places \(T_c\) near 27.416 and the corrected enclosure passed. The check does not independently establish the nonlinear transfer identities, the estimates for genuine invariant lifts, or the realization of phase tests by admissible forces. Those parts require the analytic arguments in the paper.


The final standard-library replay ran from UTC 2026-12-25T09:41:44.4724609Z to 2026-12-25T09:41:44.7300138Z and exited 0. Script SHA-256 is 4489dedd7302ca1187d69925aab2bc80e1fd09ccfb918f830396770c96be2eb2.
