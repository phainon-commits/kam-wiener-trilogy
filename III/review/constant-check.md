# Independent check of the constant

Run `python -B check_constant.py` from any directory after saving
`check_constant.py`. Python 3.10 or newer is sufficient. Leave optimization
disabled because the assertions carry the checks. The script uses only the
standard library, reads no project files, writes no files and prints the
verified strict intervals.

```text
7.2398038333896 < K < 7.2404591096114
1.0562731440295 < K / phi^4 < 1.0563687475419
Controls passed: signed convolution and negative pivot after graph truncation.
```

## Arithmetic and rounding

- Enclose the golden-ratio parameter by an integer square root at scale
  (10^{32}). Round each squared inverse distance outward at scale (10^{19}).
- For the lower bound, reduce the reference Fourier amplitudes toward zero.
  This maintains admissibility of the finite dual polynomial. Round each
  power and each binomial coefficient product to the nearest fixed-grid value,
  with ties upward. Charge the full coefficientwise error and the analytic
  tail when lowering the squared norm bound.
- For the upper bound, round every signed graph edge downward. In particular,
  use an upper bound on the magnitude of a negative edge. The finite anchored
  graph has 305 edges and 30 positive rational pivots. A convex midpoint
  bound encloses each discarded positive weight tail from above; the
  subtracted cross-correlations instead use lower weight bounds. The reciprocal
  series contributes its rounding error and a geometric tail to the upper bound.
- Round the final lower endpoint down and the positive square-root upper
  endpoint strictly up. For the normalized interval, divide the lower
  bound by the upper enclosure of φ⁴ and the upper bound by its lower
  enclosure, then round each endpoint outward. No binary floating-point
  approximations enter the inequalities.

The signed convolution control checks negative input coefficients and a zero
factor. Omitting the extra vertices gives a negative rational pivot in the
truncated comparison, so it cannot replace the matrix used in the certificate.
The check covers the scalar bounds (K) and (K/φ^4), using the dual
representation and inequalities of the paper. Extremizer coefficients,
existence and the reduction from the recovery problem are outside this check.

Sol ran the final copied script alone in an E-drive isolation directory on
2026-12-25 UTC 09:25:24.889–09:25:28.389. It exited 0 in 3.49 s.
The first development run exposed the all-zero convolution input path and
was corrected before the isolated rerun. SHA-256 of the final script is
`40ff97f7bfc8ec3d379999384615ffc96770b5569804085d651d45ad6ba6b0fa`.

