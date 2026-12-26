import KAM.III.PairLoudFinalRounding

noncomputable section
namespace KAM.III.History.LoudPhase

theorem Tuning.slope_square (s : Tuning) :
    s.b^2*(s.m*s.L)*((1-s.ratio)*(1+s.κ)) = 6*s.U^3*(s.Lstar/s.L) := by
  have h := s.cubic_mass
  unfold Tuning.K₃ at h
  field_simp [s.Lpos.ne',s.mpos.ne',s.Upos.ne'] at h ⊢
  linear_combination h

theorem Tuning.slope_square_bounds (s : Tuning) (hRatio : s.ratio ≤ 1/2)
    (hκ : |s.κ| ≤ 1/2) (hL : |s.Lstar-s.L| ≤ s.L/2) :
    2*s.U^3 ≤ s.b^2*(s.m*s.L) ∧ s.b^2*(s.m*s.L) ≤ 48*s.U^3 := by
  have h₁ : (1/2:ℝ) ≤ 1-s.ratio := by linarith only [hRatio]
  have h₂ : (1/2:ℝ) ≤ 1+s.κ := by linarith only [(abs_le.mp hκ).1]
  have h₃ : 1-s.ratio ≤ 1 := by linarith only [s.Ratiopos]
  have h₄ : 1+s.κ ≤ 3/2 := by linarith only [(abs_le.mp hκ).2]
  have hD₁ : (1/4:ℝ) ≤ (1-s.ratio)*(1+s.κ) := by
    have H := mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁])
    linarith only [H]
  have hD₂ : (1-s.ratio)*(1+s.κ) ≤ 3/2 := by
    have H := mul_le_mul h₃ h₄ (by linarith only [h₂]) (by norm_num)
    linarith only [H]
  have hl : (1/2:ℝ) ≤ s.Lstar/s.L := (le_div_iff₀ s.Lpos).mpr
    (by linarith only [(abs_le.mp hL).1])
  have hu : s.Lstar/s.L ≤ 2 := (div_le_iff₀ s.Lpos).mpr
    (by linarith only [(abs_le.mp hL).2,s.Lpos])
  have hnn : 0 ≤ s.b^2*(s.m*s.L) := by positivity [s.mpos,s.Lpos]
  have hf : 0 ≤ 6*s.U^3 := by positivity [s.Upos]
  constructor
  · have H := (mul_le_mul_of_nonneg_left hl hf).trans_eq s.slope_square.symm
    have H' := H.trans (mul_le_mul_of_nonneg_left hD₂ hnn)
    linarith only [H']
  · have H := s.slope_square.trans_le (mul_le_mul_of_nonneg_left hu hf)
    have H' := (mul_le_mul_of_nonneg_left hD₁ hnn).trans H
    linarith only [H']

end KAM.III.History.LoudPhase
