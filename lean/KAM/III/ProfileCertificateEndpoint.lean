import KAM.III.ProfileCertificateUpper
import KAM.III.ProfileCertificateInterval

/-! Scalar endpoints transfer to the certified profile interval. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open MeasureTheory

theorem interval_from_scalar_bounds
    (hLower : (7.2398038333896:ℝ) < K)
    (hU : weightedEnergy referenceSeq ≤ upperU)
    (hV : multiplierReciprocalIntegral ≤ upperV) :
    (7.2398038333896:ℝ) < K ∧ K < 7.2404591096114 ∧
      (1.0562731440295:ℝ) < K/W ∧ K/W < 1.0563687475419 := by
  have hn : 0 ≤ multiplierReciprocalIntegral := intervalIntegral.integral_nonneg
    zero_le_one (fun x _ => (inv_pos.mpr (multiplier_positive x)).le)
  have hn' : 0 ≤ upperU := by norm_num [upperU]
  exact certificate_interval_of_values hLower (constant_sq_le_reference.trans (mul_le_mul hU hV hn hn'))

end KAM.III.Profile.Certificate
