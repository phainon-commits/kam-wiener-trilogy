import KAM.III.ProfileCertificateBounds

/-! Check the rational root and the positive reference coefficient. -/
namespace KAM.III.Profile.Certificate

theorem rootLower_eq : rootLower = 223606797749978969640917366873127 := by
  decide +kernel

theorem weightLower_one_pos : 0 < weightLower 1 := by
  decide +kernel

end KAM.III.Profile.Certificate

