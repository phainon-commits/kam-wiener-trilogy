import KAM.III.PairLoudSlopeBounds

noncomputable section
namespace KAM.III.History
open Loud LoudPhase

def loudSlopeLower : ℝ := Real.sqrt (2/(12*(2:ℝ)^(mu+alpha)))
def loudSlopeUpper : ℝ := Real.sqrt (96/(6:ℝ)^(-mu))

theorem loud_slope_constants : 0<loudSlopeLower ∧ 0<loudSlopeUpper := by
  unfold loudSlopeLower loudSlopeUpper
  exact ⟨Real.sqrt_pos.mpr (by positivity),Real.sqrt_pos.mpr (by positivity)⟩

theorem Block.loud_slope_scale (b : Block) (hq : b.loud=true) (A : ℝ) (hA : 1 ≤ A)
    (s : Tuning) (hb : 0 < s.b) (hU : s.U=b.U.curr) (hm : s.m=(coeff b.slow).curr)
    (hRatio : s.ratio=(b.loudCenters hq A).ratio) (hRat : s.ratio ≤ 1/2)
    (hκ : |s.κ| ≤ 1/2) (hL : |s.Lstar-s.L| ≤ s.L/2) (hLlo : (b.k:ℝ) ≤ s.L)
    (hLhi : s.L ≤ 3*b.k) :
    let U := (b.U.curr:ℝ)
    loudSlopeLower*U^(-a) ≤ s.b ∧ s.b ≤ loudSlopeUpper*U^(-a) ∧
      loudSlopeLower/(3*A)*U^(-0.018:ℝ) ≤ s.b/(s.U*s.ratio) ∧
      s.b/(s.U*s.ratio) ≤ 2*loudSlopeUpper/A*U^(-0.018:ℝ) := by
  dsimp only
  let U := (b.U.curr:ℝ)
  have hU₀ : 0 < U := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have HA : 0 < A := zero_lt_one.trans_le hA
  have hm₀ : 0 < (6:ℝ)^(-mu) := by positivity
  have hL₁ := b.carrier_power_bounds.1.trans hLlo
  have hL₂ := hLhi.trans (mul_le_mul_of_nonneg_left b.carrier_power_bounds.2 (by norm_num))
  have hms := Loud.Block.loud_m_bounds b hq
  have hp₁ : (6:ℝ)^(-mu)/2*U^(mu+lengthPower) ≤ s.m*s.L := by
    rw [hm,Real.rpow_add hU₀]
    refine (le_of_eq (by ring)).trans (mul_le_mul hms.1 hL₁ (by positivity) (by positivity))
  have hp₂ : s.m*s.L ≤ 12*(2:ℝ)^(mu+alpha)*U^(mu+lengthPower) := by
    rw [hm,Real.rpow_add hU₀,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul hms.2 hL₂ s.Lpos.le (by positivity)).trans_eq (by ring)
  have hPow : U^(mu+lengthPower) = U^3*(U^a)^2 := by
    rw [← Real.rpow_two,← Real.rpow_mul hU₀.le,← Real.rpow_natCast,← Real.rpow_add hU₀]
    congr 1
    norm_num [a,lengthPower]
    ring
  have hs := s.slope_square_bounds hRat hκ hL
  rw [hU] at hs
  rw [hPow] at hp₁ hp₂
  have hLConst : 0 < 12*(2:ℝ)^(mu+alpha) := by positivity
  have hSq₁ : 2/(12*(2:ℝ)^(mu+alpha)) ≤ (s.b*U^a)^2 := by
    have H := hs.1.trans (mul_le_mul_of_nonneg_left hp₂ (sq_nonneg _))
    apply (div_le_iff₀ hLConst).mpr
    have HH : 2*U^3 ≤ (s.b*U^a)^2*(12*(2:ℝ)^(mu+alpha))*U^3 := by
      calc
        _ ≤ s.b^2*(12*(2:ℝ)^(mu+alpha)*(U^3*(U^a)^2)) := H
        _ = _ := by ring
    exact le_of_mul_le_mul_right (by simpa [mul_assoc] using HH) (by positivity)
  have hSq₂ : (s.b*U^a)^2 ≤ 96/(6:ℝ)^(-mu) := by
    have H := (mul_le_mul_of_nonneg_left hp₁ (sq_nonneg _)).trans hs.2
    apply (le_div_iff₀ hm₀).mpr
    have HH : ((s.b*U^a)^2*(6:ℝ)^(-mu))*U^3 ≤ 96*U^3 := by
      have HH' := mul_le_mul_of_nonneg_left H (show (0:ℝ) ≤ 2 by norm_num)
      calc
        _ = 2*(s.b^2*((6:ℝ)^(-mu)/2*(U^3*(U^a)^2))) := by ring
        _ ≤ 2*(48*U^3) := HH'
        _ = _ := by ring
    exact le_of_mul_le_mul_right HH (by positivity)
  have hUa := Real.rpow_pos_of_pos hU₀ a
  have hl₁ : loudSlopeLower ≤ s.b*U^a := (Real.sqrt_le_left (by positivity)).2 hSq₁
  have hh₁ : s.b*U^a ≤ loudSlopeUpper := (Real.le_sqrt (by positivity) (by positivity)).2 hSq₂
  have hneg : U^(-a) = (U^a)⁻¹ := Real.rpow_neg hU₀.le _
  have hl₂ : loudSlopeLower*U^(-a) ≤ s.b := by rw [hneg,← div_eq_mul_inv,div_le_iff₀ hUa]; exact hl₁
  have hh₂ : s.b ≤ loudSlopeUpper*U^(-a) := by rw [hneg,← div_eq_mul_inv,le_div_iff₀ hUa]; exact hh₁
  obtain ⟨hR₁,hR₂,_,_⟩ := b.center_basic_bounds hq A hA
  change A/2*U^(χ-1) ≤ (b.loudCenters hq A).ratio at hR₁
  change (b.loudCenters hq A).ratio ≤ 3*A*U^(χ-1) at hR₂
  rw [← hRatio] at hR₁ hR₂
  have hχ : U^χ=U*U^(χ-1) := by
    calc
      _ = U^(1+(χ-1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hU₀,Real.rpow_one]
  have hL' : A/2*U^χ ≤ U*s.ratio := by
    rw [hχ]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hR₁ hU₀.le)
  have hH' : U*s.ratio ≤ 3*A*U^χ := by
    rw [hχ]
    exact (mul_le_mul_of_nonneg_left hR₂ hU₀.le).trans_eq (by ring)
  have heχ : U^(-0.018:ℝ)*U^χ = U^(-a) := by
    rw [← Real.rpow_add hU₀]
    congr 1
    unfold χ
    ring
  refine ⟨hl₂,hh₂,?_,?_⟩
  · rw [hU,le_div_iff₀ (mul_pos hU₀ s.Ratiopos)]
    calc
      _ ≤ (loudSlopeLower/(3*A)*U^(-0.018:ℝ))*(3*A*U^χ) :=
        mul_le_mul_of_nonneg_left hH' (by positivity [loud_slope_constants.1])
      _ = loudSlopeLower*U^(-a) := by
        rw [show loudSlopeLower/(3*A)*U^(-0.018:ℝ)*(3*A*U^χ)=
          loudSlopeLower*(U^(-0.018:ℝ)*U^χ) by field_simp,heχ]
      _ ≤ _ := hl₂
  · rw [hU,div_le_iff₀ (mul_pos hU₀ s.Ratiopos)]
    calc
      _ ≤ loudSlopeUpper*U^(-a) := hh₂
      _ = (2*loudSlopeUpper/A*U^(-0.018:ℝ))*(A/2*U^χ) := by
        rw [show 2*loudSlopeUpper/A*U^(-0.018:ℝ)*(A/2*U^χ)=
          loudSlopeUpper*(U^(-0.018:ℝ)*U^χ) by field_simp,heχ]
      _ ≤ _ := mul_le_mul_of_nonneg_left hL' (by positivity [loud_slope_constants.2])

end KAM.III.History
