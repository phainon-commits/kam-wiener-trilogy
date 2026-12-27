import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two powers in the one-frequency displacement estimate. -/
noncomputable section
namespace KAM.Supplement

/-- The amplitudes and the inverse divisor give explicit constants in the two
single-frequency estimates. The variable d denotes the inverse divisor. -/
theorem single_frequency_powers {P Q q a d C : ℝ}
    (hP : 1 ≤ P) (hQ₀ : 0 ≤ Q) (hQ : Q ≤ 2 * P^(1.72:ℝ))
    (hq : P/2 ≤ q) (ha₀ : 0 ≤ a) (ha : a ≤ P^(-0.004:ℝ) * q^(-5.01:ℝ))
    (hd₀ : 0 ≤ d) (hd : d ≤ C * P) :
    Q^5 * q * a^2 ≤ (2:ℝ)^(14.02:ℝ) * P^(-0.428:ℝ) ∧
    Q * a * d^2 ≤ (2:ℝ)^(6.01:ℝ) * C^2 * P^(-1.294:ℝ) := by
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hpHalf : 0 < P/2 := div_pos hp (by norm_num)
  have hq₀ : 0 < q := hpHalf.trans_le hq
  have hCut {e : ℝ} (he : e ≤ 0) : q^e ≤ (2:ℝ)^(-e) * P^e := by
    calc
      q^e ≤ (P/2)^e := Real.rpow_le_rpow_of_nonpos hpHalf hq he
      _ = _ := by
        rw [Real.div_rpow hp.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
          div_eq_mul_inv,mul_comm]
  constructor
  · have hQ5 : Q^5 ≤ 32 * P^(8.6:ℝ) := by
      refine (pow_le_pow_left₀ hQ₀ hQ 5).trans_eq ?_
      rw [mul_pow,← Real.rpow_natCast (P^(1.72:ℝ)) 5,← Real.rpow_mul hp.le]
      norm_num
    have hShift : q * q^(-10.02:ℝ) = q^(-9.02:ℝ) := by
      rw [mul_comm,← Real.rpow_add_one hq₀.ne']
      norm_num
    have hAmp : q * (P^(-0.004:ℝ) * q^(-5.01:ℝ))^2 = P^(-0.008:ℝ) * q^(-9.02:ℝ) := by
      calc
        _ = P^(-0.008:ℝ) * (q * q^(-10.02:ℝ)) := by
          rw [mul_pow,← Real.rpow_two (P^(-0.004:ℝ)),← Real.rpow_mul hp.le,
            ← Real.rpow_two (q^(-5.01:ℝ)),← Real.rpow_mul hq₀.le,
            show (-0.004:ℝ)*2 = -0.008 by norm_num,show (-5.01:ℝ)*2 = -10.02 by norm_num]
          ring
        _ = _ := by rw [hShift]
    have hq9 : q^(-9.02:ℝ) ≤ (2:ℝ)^(9.02:ℝ) * P^(-9.02:ℝ) := by
      simpa only [neg_neg] using hCut (by norm_num : (-9.02:ℝ) ≤ 0)
    calc
      Q^5 * q * a^2 ≤ (32 * P^(8.6:ℝ)) * (q * (P^(-0.004:ℝ) * q^(-5.01:ℝ))^2) := by
        rw [mul_assoc (Q^5) q]
        exact mul_le_mul hQ5 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₀ ha 2) hq₀.le)
          (by positivity) (by positivity)
      _ = (32 * P^(8.6:ℝ)) * (P^(-0.008:ℝ) * q^(-9.02:ℝ)) := by rw [hAmp]
      _ ≤ (32 * P^(8.6:ℝ)) * (P^(-0.008:ℝ) * ((2:ℝ)^(9.02:ℝ) * P^(-9.02:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq9 (by positivity)) (by positivity)
      _ = (32 * (2:ℝ)^(9.02:ℝ)) * (P^(8.6:ℝ) * P^(-0.008:ℝ) * P^(-9.02:ℝ)) := by ring
      _ = _ := by
        rw [show (32:ℝ) = (2:ℝ)^(5:ℝ) by rw [Real.rpow_ofNat]; norm_num,
          ← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add hp,← Real.rpow_add hp]
        norm_num
  · have hq5 : q^(-5.01:ℝ) ≤ (2:ℝ)^(5.01:ℝ) * P^(-5.01:ℝ) := by
      simpa only [neg_neg] using hCut (by norm_num : (-5.01:ℝ) ≤ 0)
    calc
      Q * a * d^2 ≤ (2 * P^(1.72:ℝ)) * (P^(-0.004:ℝ) * q^(-5.01:ℝ)) * (C*P)^2 :=
        mul_le_mul (mul_le_mul hQ ha ha₀ (by positivity)) (pow_le_pow_left₀ hd₀ hd 2)
          (sq_nonneg _) (by positivity)
      _ ≤ (2 * P^(1.72:ℝ)) * (P^(-0.004:ℝ) * ((2:ℝ)^(5.01:ℝ) * P^(-5.01:ℝ))) * (C*P)^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq5 (by positivity)) (by positivity))
          (sq_nonneg _)
      _ = (2 * (2:ℝ)^(5.01:ℝ)) * C^2 *
          (P^(1.72:ℝ) * P^(-0.004:ℝ) * P^(-5.01:ℝ) * P^(2:ℝ)) := by
        rw [Real.rpow_two]
        ring
      _ = _ := by
        conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (2:ℝ)]
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add hp,
          ← Real.rpow_add hp,← Real.rpow_add hp]
        norm_num

end KAM.Supplement
