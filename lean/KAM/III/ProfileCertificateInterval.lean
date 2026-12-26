import KAM.III.ProfileCertificateBounds

/-! The final rational comparison for the interval of the cluster constant. -/
noncomputable section
namespace KAM.III.Profile.Certificate

def upperU : ℝ := 804389778123760007/(16*10^15)
def upperV : ℝ := 162931732673908487/(15625*10^13)

theorem peak_enclosed : (6.85410196624968454:ℝ) < W ∧ W < 6.85410196624968455 := by
  have h₁ : (2.236067977499789694:ℝ) < Real.sqrt 5 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have h₂ : Real.sqrt 5 < (2.236067977499789697:ℝ) := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have he : W = (7+3*Real.sqrt 5)/2 := by
    unfold W w golden
    norm_num only [Int.cast_one]
    let t := 1-(Real.sqrt 5-1)/2
    let v := (7+3*Real.sqrt 5)/2
    change (t^2)⁻¹ = v
    have ht : t ≠ 0 := by unfold t; linarith
    have htv : t^2*v = 1 := by
      unfold t v
      linear_combination (3*Real.sqrt 5-11)/8*hsq
    calc
      _ = (t^2)⁻¹*(t^2*v) := by rw [htv,mul_one]
      _ = v := by rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ht),one_mul]
  rw [he]
  constructor <;> linarith only [h₁,h₂]

theorem certificate_interval_of_values
    (hLower : (7.2398038333896:ℝ) < K)
    (hUpper : K^2 ≤ upperU*upperV) :
    (7.2398038333896:ℝ) < K ∧ K < 7.2404591096114 ∧
      (1.0562731440295:ℝ) < K/W ∧ K/W < 1.0563687475419 := by
  have h₁ : upperU*upperV < (7.2404591096114:ℝ)^2 := by norm_num [upperU,upperV]
  have hW : 0 < W := (by norm_num : (0:ℝ) < 6.85410196624968454).trans peak_enclosed.1
  have hK' : K < (7.2404591096114:ℝ) := by
    by_contra hge
    exact (not_le.mpr (hUpper.trans_lt h₁)) (pow_le_pow_left₀ (by norm_num)
      (le_of_not_gt hge) 2)
  refine ⟨hLower,hK',?_,?_⟩
  · apply (lt_div_iff₀ hW).2
    have h := mul_lt_mul_of_pos_left peak_enclosed.2 (by norm_num : (0:ℝ) < 1.0562731440295)
    linarith only [h,hLower]
  · apply (div_lt_iff₀ hW).2
    have h := mul_lt_mul_of_pos_left peak_enclosed.1 (by norm_num : (0:ℝ) < 1.0563687475419)
    linarith only [h,hK']

end KAM.III.Profile.Certificate
