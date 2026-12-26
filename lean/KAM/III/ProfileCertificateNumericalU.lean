import KAM.III.ProfileCertificateUpperU

/-! Kernel evaluation of the rational upper bound for the reference energy. -/
noncomputable section
namespace KAM.III.Profile.Certificate

def rationalU : ℚ := 804389778123760007/(16*10^15)

set_option maxRecDepth 4096 in
theorem reference_energy_rational_upper :
    weightedUpperAt 768 ≤ rationalU := by
  decide +kernel

theorem reference_energy_upperU : weightedEnergy referenceSeq ≤ upperU := by
  refine (weightedUpper_sound (N:=768) (by norm_num)).trans ?_
  have h : (weightedUpperAt 768:ℝ) ≤ (rationalU:ℝ) :=
    Rat.cast_le.mpr reference_energy_rational_upper
  have he : (rationalU:ℝ) = upperU := by norm_num [upperU,rationalU]
  rwa [he] at h

end KAM.III.Profile.Certificate


