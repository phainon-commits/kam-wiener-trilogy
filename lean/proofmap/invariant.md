# Invariant curves as a consequence of Paper I

The small-parameter existence problem in
[Lean Eval](https://lean-lang.org/eval/problems/kam_invariant_curve/)
provides an independent test of the analytic part of the argument.
The reference statement is
[the KAM problem at revision f5593c4](https://github.com/leanprover/lean-eval/blob/f5593c4cd205f13137c977037708e8f87f338f3f/LeanEval/Dynamics/KAM.lean).
The problem file supplies the arithmetic definition and the question.
Our formalization uses the shell iteration in this repository.

* `Smooth.Diophantine.strip` converts the lower bound for all rational
  approximants to the chord condition with exponent one. It also proves
  irrationality.
* `Smooth.real_modes` obtains all Wiener moments by integration by parts
  and summability of inverse squares. It identifies the Fourier expansion
  pointwise using [Mathlib's circle inversion theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Fourier/AddCircle.html).
* `Smooth.normalize` divides by one plus the cubic Wiener norm.
  `Shell.real_branch` constructs a real strictly increasing lift at a radius
  depending only on the arithmetic constants after that normalization.
* `Shell.Regime.smooth_lift` works with the same limit and the same parameter
  interval for all derivative orders. Higher moments enter the estimates
  after convergence has already been proved.
* `KAM.I.smooth_invariant_curve` allows any smooth real periodic input of
  zero mean. `KAM.I.kam_invariant_curve` specializes it to the analytic
  input and includes the nonconstancy premise from the question.

The two results are ancillary corollaries. Neither contributes an extra row
to the inventory of the three papers. This repository is independent of the
Lean Eval submission process.
