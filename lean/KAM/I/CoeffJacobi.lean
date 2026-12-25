import Mathlib.Tactic.Ring

/-! Algebraic Jacobi identity at an exact solution, prior to analytic bounds.
The three entries of h represent the slope h′ at x, x+ω and x−ω. -/
namespace KAM.I.Coeff

section
variable {R : Type*} [CommRing R]

/-- Positive and negative first differences, multiplied by the two adjacent
slopes. This is the pointwise expression for δ₋(h′h′₊ δ₊w). -/
def flux (h hp hm w wp wm : R) : R :=
  h*hp*(wp-w) + h*hm*(wm-w)

/-- Pointwise expression for h′ J_h(h′w). -/
def jacobiWeighted (h hp hm pot w wp wm : R) : R :=
  h*(hp*wp + hm*wm - 2*(h*w) - pot*(h*w))

/-- Exact factorization does not require division, so it holds also in any
commutative square-zero coefficient algebra. -/
theorem jacobi_factorization (h hp hm pot w wp wm : R)
    (kernel : hp+hm-2*h-pot*h = 0) :
    jacobiWeighted h hp hm pot w wp wm = flux h hp hm w wp wm := by
  calc
    jacobiWeighted h hp hm pot w wp wm =
        flux h hp hm w wp wm + (h*w)*(hp+hm-2*h-pot*h) := by
      unfold jacobiWeighted flux
      ring
    _ = flux h hp hm w wp wm := by rw [kernel, mul_zero, add_zero]

end

/-- A single root with k_i and a disjoint list of child outputs has momentum
given by adding the root and all child momenta. -/
def momentum (ks : List ℤ) : ℤ := ks.sum

theorem momentum_append (ks ls : List ℤ) :
    momentum (ks ++ ls) = momentum ks + momentum ls := by
  simp [momentum]

end KAM.I.Coeff
