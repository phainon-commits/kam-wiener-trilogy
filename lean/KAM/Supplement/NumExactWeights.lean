import KAM.III.ProfileEnergy
import KAM.Supplement.VarNumericWeights

/-! Numerical thresholds in the principal-row Cauchy–Schwarz bounds. -/
noncomputable section
namespace KAM.Supplement

open KAM.III.Profile

/-- The square of the absolute-weight norm away from the principal Fourier row. -/
def offCenterSquare : ℝ := ∑' j : ℤ, if j=1 then 0 else (w j)^2

theorem offCenterSquare_sqrt_lt : Real.sqrt offCenterSquare < 2.75 := by
  have hm : 0 ≤ offCenterSquare := tsum_nonneg fun j => by split <;> positivity
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.75) h 2
  rw [Real.sq_sqrt hm] at hh
  exact (not_le_of_gt offPeakSquare_lt) hh

theorem two_missing_neighbors_price :
    Real.sqrt (W^2+offCenterSquare-(w 0)^2-(w 2)^2) < 7 := by
  have hW : W^2 ≤ (6.8542:ℝ)^2 := pow_le_pow_left₀ (weight_nonneg 1) peak_interval.2.le 2
  have hW0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.60) w0_bounds.1 2
  have hs : offCenterSquare < (2.75:ℝ)^2 := offPeakSquare_lt
  let v := W^2+offCenterSquare-(w 0)^2-(w 2)^2
  have hv : v < (7:ℝ)^2 := by
    change W^2+offCenterSquare-(w 0)^2-(w 2)^2 < _
    exact by linarith only [hW,hW0,hs,sq_nonneg (w 2)]
  change Real.sqrt v < 7
  by_cases hv₀ : 0 ≤ v
  · by_contra! hn
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) hn 2
    rw [Real.sq_sqrt hv₀] at hh
    exact (not_le_of_gt hv) hh
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hv₀)]
    norm_num

theorem wrong_carrier_weight_price : (W+Real.sqrt offCenterSquare)/Real.sqrt 2 < 7 := by
  apply (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))).2
  have hh : (1.4:ℝ) < Real.sqrt 2 := by
    by_contra! h
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h 2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at he
    norm_num at he
  linarith only [peak_interval.2,offCenterSquare_sqrt_lt,hh]

theorem large_amplitude_weight_price :
    4*Real.sqrt offCenterSquare/3 < W ∧ 0.8*W+0.6*Real.sqrt offCenterSquare < 7.14 := by
  constructor
  · linarith only [peak_interval.1,offCenterSquare_sqrt_lt]
  · linarith only [peak_interval.2,offCenterSquare_sqrt_lt]

end KAM.Supplement
