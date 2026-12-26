# Physical variations in Paper I

The theorem for one mode is `KAM.I.Strip.single_wave`. Its constant is
chosen before the irrational rotation, the scales, the lift and the integer
mode. It constructs the reciprocal of the Jacobi product, with a quantitative
lower bound on its constant coefficient. The lift may be complex.
`KAM.I.Strip.wave_family` gives the finite sum with a common reciprocal.

## The estimate

For a carrier $f$ of frequency $p$, set $g=h'f$. The transport identity
`carrier_identity` gives $p g_i=i f_i$. The estimates in
`carrier_physical` apply Parseval separately to $f$, $g$, and $g-f$.
The last one costs a factor $1/\nu$.

`Transport.total` uses Cauchy–Schwarz with the square summable sequence
$1/|i-p|$ away from the centre. It gives a Wiener cost of order $L/\nu$.
This is weaker than the square root estimate in the paper and suffices for
the theorem. Indeed `Band.gain` gives $L Z_0/\nu \le Z$. This uses the proved
implication from bounded kernel to $A \ge 2$, including the endpoint.
`Transport.low` retains the stronger bound for the low rows by using
$|i-p| \ge |p|/2$.

`Band.total` first estimates every finite partial sum. On low rows the
first inversion uses the factor $i/p$, while `Band.low_first` passes
the remaining low-row saving to the second inversion. `Band.twice` handles
the common diagonal. The identity in `adjustment_error` estimates both
the convolution with the deviation from the identity and the scalar
obstruction. The deviation is of order $1/\nu$, which cancels the extra
$\nu$ in `Band.arbitrary`. The combination is `Band.mixed`.

`Band.physical` spends a third of the initial width at each inversion,
then recentres. `Band.wave` uses the remaining third to pass to the
polynomial Wiener norm. `Band.response_add` establishes summability of
each intermediate sequence before distributing the convolutions. Finally
`Newton.Hol.affine_derivative` identifies the analytic derivative of the
normalized branch with this response in every Fourier coordinate.
