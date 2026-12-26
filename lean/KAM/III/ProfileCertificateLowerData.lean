import KAM.III.ProfileCertificateLower
import KAM.III.ProfileCertificateEdges
import KAM.III.ProfileCertificateRoot

/-! The rational dual polynomial used in the lower certificate. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

def lowerScale : ℚ := weightLower 1

theorem lowerScale_pos : 0 < lowerScale := weightLower_one_pos

def lowerWitness (j : ℤ) : ℚ :=
  if -512 ≤ j ∧ j ≤ 513 then
    if j=1 then lowerScale
    else (if j ≤ 0 then -1 else 1)*lowerScale*roundDown (weightLower j/lowerScale)
  else 0

theorem roundDown_nonneg {q : ℚ} (hq : 0 ≤ q) : 0 ≤ roundDown q := by
  unfold roundDown
  apply div_nonneg _ (by positivity)
  exact_mod_cast Int.floor_nonneg.mpr (show 0 ≤ q*(grid:ℚ) by positivity)

theorem lowerWitness_bound (j : ℤ) : ‖(lowerWitness j:ℂ)‖ ≤ w j := by
  rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,← Rat.cast_abs]
  have hq : |lowerWitness j| ≤ weightLower j := by
    unfold lowerWitness
    split_ifs with hj h₁ h₂
    · subst j
      rw [abs_of_nonneg lowerScale_pos.le]
      rfl
    · have hq : 0 ≤ roundDown (weightLower j/lowerScale) :=
        roundDown_nonneg (div_nonneg (weightLower_nonneg j) lowerScale_pos.le)
      simp only [neg_one_mul,abs_mul,abs_neg,abs_of_nonneg lowerScale_pos.le,abs_of_nonneg hq]
      exact (mul_le_mul_of_nonneg_left (roundDown_le _) lowerScale_pos.le).trans_eq
        (mul_div_cancel₀ _ lowerScale_pos.ne')
    · have hq : 0 ≤ roundDown (weightLower j/lowerScale) :=
        roundDown_nonneg (div_nonneg (weightLower_nonneg j) lowerScale_pos.le)
      simp only [one_mul,abs_mul,abs_of_nonneg lowerScale_pos.le,abs_of_nonneg hq]
      exact (mul_le_mul_of_nonneg_left (roundDown_le _) lowerScale_pos.le).trans_eq
        (mul_div_cancel₀ _ lowerScale_pos.ne')
    · simp [weightLower_nonneg j]
  exact (Rat.cast_le.mpr hq).trans (weight_lower_sound j)

theorem lowerWitness_mem : Mem 0 (fun j => (lowerWitness j:ℂ)) :=
  dual_mem lowerWitness_bound

theorem lower_witness_value : dualVal (fun j => (lowerWitness j:ℂ)) ≤ K :=
  dual_le_K lowerWitness_bound

end KAM.III.Profile.Certificate

