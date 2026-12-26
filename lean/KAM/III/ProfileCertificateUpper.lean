import KAM.III.ProfileCertificateComparison
import KAM.III.ProfileCertificateNormalize
import KAM.III.ProfileCertificateWeighted

/-! Reduction of the upper constant to the two scalar integrals in the paper. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip MeasureTheory

def multiplierReciprocalIntegral : ℝ := ∫ x in (0:ℝ)..1, (multiplier x)⁻¹

theorem constant_sq_le_reference :
    K^2 ≤ weightedEnergy referenceSeq * multiplierReciprocalIntegral := by
  obtain ⟨v,hv,hK⟩ := dual_maximum
  obtain ⟨b,hb,h₀,h₁,hd⟩ := phase_anchors hv
  let u := fun j => b j/(signedWeight j:ℂ)
  have hS (j : ℤ) : (signedWeight j:ℂ) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [Complex.norm_real,Real.norm_eq_abs,signedWeight_abs]
    exact (phase_weight_pos j).ne'
  have hu (j : ℤ) : ‖u j‖ = 1 := by
    unfold u
    rw [norm_div,hb,Complex.norm_real,Real.norm_eq_abs,signedWeight_abs,div_self (phase_weight_pos j).ne']
  have he (j : ℤ) : anchoredSeq u j = b j := by
    unfold anchoredSeq u
    field_simp [hS j]
  have hA₀ : u 0 = 1 := by
    unfold u signedWeight
    rw [h₀,if_pos le_rfl,div_self (Complex.ofReal_ne_zero.mpr (phase_weight_pos 0).ne')]
  have hA₁ : u 1 = 1 := by
    unfold u signedWeight
    rw [h₁,if_neg (by omega),Complex.ofReal_neg,← W,div_self]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (phase_weight_pos 1).ne')
  have hMax := anchored_weighted_max u hA₀ hA₁ hu
  rw [funext he] at hMax
  have hc := (dual_mem (fun j => (hb j).le)).continuous_eval le_rfl
  have hbound := weighted_integral_bound multiplier (fun x => ‖eval b x‖)
    multiplier_continuous hc.norm multiplier_positive
  have hR : 0 ≤ multiplierReciprocalIntegral := intervalIntegral.integral_nonneg
    zero_le_one (fun x _ => (inv_pos.mpr (multiplier_positive x)).le)
  rw [hK,← hd]
  exact hbound.trans (mul_le_mul_of_nonneg_right hMax hR)

end KAM.III.Profile.Certificate
