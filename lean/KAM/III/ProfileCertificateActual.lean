import KAM.III.ProfileCertificateEndpoint
import KAM.III.ProfileCertificateNumericalU
import KAM.III.ProfileCertificateNumericalV
import KAM.III.ProfileCertificateNumericalLower

/-! The certified interval of the paired-jump cluster constant. -/
noncomputable section
namespace KAM.III.Profile.Certificate

theorem cluster_constant_interval :
    (7.2398038333896:ℝ) < K ∧ K < 7.2404591096114 ∧
      (1.0562731440295:ℝ) < K/W ∧ K/W < 1.0563687475419 :=
  interval_from_scalar_bounds lower_endpoint reference_energy_upperU reciprocal_integral_upperV

end KAM.III.Profile.Certificate
