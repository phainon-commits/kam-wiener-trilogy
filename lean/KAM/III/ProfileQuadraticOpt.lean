import KAM.III.ProfileQuadraticValue

/-! Scalar maximization of the one-harmonic quadratic expansion. -/
noncomputable section
namespace KAM.III.Profile

def onsetRate : ℝ := initialSlope/W

def onsetCurvature : ℝ := bend+initialSlope^2/W

theorem onset_curvature_pos : 0 < onsetCurvature := by
  have h := weight_summable.sum_le_tsum ({-1,3}:Finset ℤ) (fun j _ => weight_nonneg j)
  norm_num at h
  change w (-1)+w 3 ≤ mass at h
  have hW : 0 < W := (by norm_num : (0:ℝ) < 6.85).trans_le peak_lower
  unfold onsetCurvature bend
  have hq : 0 ≤ initialSlope^2/W := by positivity
  linarith only [h,hq,mass_lt,peak_lower]

theorem onsetRate_pos : 0 < onsetRate :=
  div_pos initialSlope_pos ((by norm_num : (0:ℝ) < 6.85).trans_le peak_lower)

theorem onsetRate_mul_peak : onsetRate*W = initialSlope := by
  unfold onsetRate
  exact div_mul_cancel₀ _ ((by norm_num : (0:ℝ) < 6.85).trans_le peak_lower).ne'

theorem onsetCurvature_eq : onsetCurvature = bend+onsetRate*initialSlope := by
  unfold onsetCurvature onsetRate
  ring

theorem onset_rate_identity {ε : ℝ} (he : 0 ≤ ε) :
    2*Real.pi/(onset*(1+ε)) = onsetRate/(1+ε) := by
  have hW : 0 < W := (by norm_num : (0:ℝ) < 6.85).trans_le peak_lower
  have hp := Real.pi_pos
  have he' : 0 < 1+ε := by linarith
  unfold onset onsetRate
  field_simp [hW.ne',hp.ne',he'.ne',initialSlope_pos.ne']

theorem onset_amplitude_bound {ε z : ℝ} (he : 0 ≤ ε) (hz : 0 ≤ z)
    (h : W ≤ (1-onsetRate*z/(1+ε))*(W+initialSlope*z)) :
    z ≤ ε/onsetRate := by
  have hp : 0 < 1+ε := by linarith
  have hk := onsetRate_pos
  rcases hz.eq_or_lt with hz|hz
  · rw [← hz]
    positivity
  have h' := mul_le_mul_of_nonneg_right h hp.le
  have heq : (1-onsetRate*z/(1+ε))*(W+initialSlope*z)*(1+ε) =
      W*(1+ε)+z*initialSlope*(ε-onsetRate*z) := by
    calc
      _ = ((1+ε)-onsetRate*z)*(W+initialSlope*z) := by
        rw [mul_right_comm,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
      _ = _ := by linear_combination -z*onsetRate_mul_peak
  rw [heq] at h'
  have hc : 0 ≤ (z*initialSlope)*(ε-onsetRate*z) := by linarith only [h']
  have hc' := nonneg_of_mul_nonneg_right hc (mul_pos hz initialSlope_pos)
  apply (le_div_iff₀ hk).2
  linarith only [hc']

theorem quadratic_complete_square (ε z : ℝ) :
    W+initialSlope*ε*z-onsetCurvature*z^2 =
      W+(initialSlope^2/(4*onsetCurvature))*ε^2 -
        onsetCurvature*(z-initialSlope/(2*onsetCurvature)*ε)^2 := by
  field_simp [onset_curvature_pos.ne']
  ring

end KAM.III.Profile


