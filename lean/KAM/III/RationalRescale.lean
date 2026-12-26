import KAM.III.RationalCutoffUniform

noncomputable section
namespace KAM.III
open MeasureTheory intervalIntegral

theorem rational_integrals_rescale (F : ℝ → ℂ) (U : ℝ) :
    (∫ x in (0:ℝ)..1/U, F x) =
      ∫ z in (0:ℝ)..1, (U:ℂ)⁻¹*F (z/U) := by
  rw [intervalIntegral.integral_const_mul]
  simpa only [zero_div,Complex.real_smul,Complex.ofReal_inv] using
    (intervalIntegral.inv_smul_integral_comp_div (a := (0:ℝ)) (b := (1:ℝ)) F U).symm

end KAM.III
