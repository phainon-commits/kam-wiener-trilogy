import KAM.Supplement.JetAsymptotic

/-! Exponents in the original fixed-bandwidth extraction. -/
noncomputable section
namespace KAM.Supplement
open KAM.III

def bandScale (p : ℝ) : ℝ := p^(-0.004:ℝ)*p^(-0.98*r)

theorem band_scale_eq {p : ℝ} (hp : 0 < p) : bandScale p=p^(-4.9138:ℝ) := by
  unfold bandScale
  rw [← Real.rpow_add hp]
  norm_num [r]

theorem band_freeze_power {p Q : ℝ} (hp : 0 < p) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2*p^(1.72:ℝ)) :
    Q^5*p*(bandScale p)^2 ≤ 32*p^(-0.2276:ℝ) := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ0 hQ 5) hp.le)
    (sq_nonneg _)).trans_eq ?_
  rw [band_scale_eq hp,mul_pow,← Real.rpow_natCast (p^(1.72:ℝ)) 5,← Real.rpow_mul hp.le,
    ← Real.rpow_two (p^(-4.9138:ℝ)),← Real.rpow_mul hp.le]
  rw [mul_assoc (2^5:ℝ),mul_assoc (2^5:ℝ)]
  conv_lhs => arg 2; arg 1; arg 2; rw [← Real.rpow_one p]
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  norm_num

theorem band_off_power {p Q : ℝ} (hp : 0 < p) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2*p^(1.72:ℝ)) :
    Q^2*p*bandScale p ≤ 4*p^(-0.4738:ℝ) := by
  have hB : 0 ≤ bandScale p := by rw [band_scale_eq hp]; positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ0 hQ 2) hp.le)
    hB).trans_eq ?_
  rw [band_scale_eq hp,mul_pow,← Real.rpow_two (p^(1.72:ℝ)),← Real.rpow_mul hp.le]
  rw [mul_assoc (2^2:ℝ),mul_assoc (2^2:ℝ)]
  conv_lhs => arg 2; arg 1; arg 2; rw [← Real.rpow_one p]
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  norm_num

theorem band_amplitude_power {p Q : ℝ} (hp : 0 < p) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2*p^(1.72:ℝ)) :
    Q^3*bandScale p ≤ 8*p^(0.2462:ℝ) := by
  have hB : 0 ≤ bandScale p := by rw [band_scale_eq hp]; positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ0 hQ 3) hB).trans_eq ?_
  rw [band_scale_eq hp,mul_pow,← Real.rpow_natCast (p^(1.72:ℝ)) 3,← Real.rpow_mul hp.le,
    mul_assoc,← Real.rpow_add hp]
  norm_num

theorem band_late_power {p Q : ℝ} (hp : 0 < p) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2*p^(1.72:ℝ)) :
    Q^3*bandScale p*p^(-0.497:ℝ) ≤ 8*p^(-0.2508:ℝ) := by
  refine (mul_le_mul_of_nonneg_right (band_amplitude_power hp hQ0 hQ) (by positivity)).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add hp]
  norm_num

theorem band_carrier_Taylor_powers {p : ℝ} (hp : 0 < p) :
    p^(0.2462:ℝ)*p^(0.495:ℝ)/p = p^(-0.2588:ℝ) ∧
    p^(1.72:ℝ)*p^(0.995:ℝ)/p^3 = p^(-0.285:ℝ) := by
  constructor
  · rw [← Real.rpow_add hp]
    conv_lhs => arg 2; rw [← Real.rpow_one p]
    rw [← Real.rpow_sub hp]
    norm_num
  · rw [← Real.rpow_add hp,← Real.rpow_natCast p 3,← Real.rpow_sub hp]
    norm_num

end KAM.Supplement
