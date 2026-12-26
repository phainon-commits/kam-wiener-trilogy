import KAM.III.ProfileTransitionConvolutionBudget

/-! The retained multiplier tail at the paper's progression cutoff. -/
noncomputable section
namespace KAM.III.Profile

theorem transition_tail_rate (p : Phase) {P : ℝ} (hP : 1 ≤ P)
    {F : ℝ} (hF : 0 ≤ F) (hp : p.cost ≤ F*P^(0.0001:ℝ)) :
    2*(p.cost^2+p.cost)/(⌊P^(0.001:ℝ)⌋₊:ℝ) ≤
      4*(F^2+F)*P^(-0.0008:ℝ) := by
  let H := ⌊P^(0.001:ℝ)⌋₊
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hH₀ : (1:ℝ) ≤ P^(0.001:ℝ) := Real.one_le_rpow hP (by norm_num)
  have hH' : 0 < H := Nat.floor_pos.mpr hH₀
  have hH : 0 < (H:ℝ) := by exact_mod_cast hH'
  have hH₁ : 1 ≤ (H:ℝ) := by exact_mod_cast hH'
  have hcut : P^(0.001:ℝ) ≤ 2*(H:ℝ) := by
    have h := Nat.lt_floor_add_one (P^(0.001:ℝ))
    change _ < (H:ℝ)+1 at h
    linarith only [h,hH₁]
  have hz : 0 ≤ p.cost := p.cost_nonneg
  have hq := pow_le_pow_left₀ hz hp 2
  have ha : 0 ≤ F^2+F := add_nonneg (sq_nonneg _) hF
  have hb : p.cost^2+p.cost ≤ (F^2+F)*P^(0.0002:ℝ) := by
    rw [mul_pow,← Real.rpow_natCast (P^(0.0001:ℝ)) 2,← Real.rpow_mul hP₀.le,
      show (0.0001:ℝ)*(2:ℕ) = 0.0002 by norm_num] at hq
    have hc := hp.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hP (show (0.0001:ℝ) ≤ 0.0002 by norm_num)) hF)
    linarith only [hq,hc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hH.le).trans ?_
  apply (div_le_iff₀ hH).2
  have h := mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ 2*(F^2+F)*P^(-0.0008:ℝ))
  have he : P^(-0.0008:ℝ)*P^(0.001:ℝ) = P^(0.0002:ℝ) := by
    rw [← Real.rpow_add hP₀]
    norm_num
  calc
    2*((F^2+F)*P^(0.0002:ℝ)) = (2*(F^2+F)*P^(-0.0008:ℝ))*P^(0.001:ℝ) := by
      rw [mul_assoc (2*(F^2+F)),he]
      ring
    _ ≤ (2*(F^2+F)*P^(-0.0008:ℝ))*(2*(H:ℝ)) := h
    _ = 4*(F^2+F)*P^(-0.0008:ℝ)*(H:ℝ) := by ring

end KAM.III.Profile
