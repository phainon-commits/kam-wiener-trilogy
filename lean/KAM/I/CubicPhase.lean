import KAM.I.Cubic
import Mathlib.Analysis.Complex.Basic

namespace KAM.I.Cubic

/-- The rational divisor is the real inverse-square chord when the phase
lies on the unit circle. This connects the exact cancellation to the
physical Fourier multiplier, prior to any uniform estimate. -/
theorem phaseWeight_unit (x : ℂ) (hu : ‖x‖ = 1) (h1 : x ≠ 1) :
    phaseWeight x = ((‖x-1‖^2 : ℝ) : ℂ)⁻¹ := by
  have hn : x ≠ 0 := by
    intro h
    simp [h] at hu
  have hc : starRingEnd ℂ x = x⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu]
    simp
  rw [phaseWeight_inverse x hn h1]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one, hc]
  have hmul : x*x⁻¹ = 1 := mul_inv_cancel₀ hn
  calc
    _ = x*x⁻¹-x-x⁻¹+1 := by rw [hmul]; ring
    _ = _ := by ring

end KAM.I.Cubic
