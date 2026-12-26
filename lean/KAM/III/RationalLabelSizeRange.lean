import KAM.III.RationalActualLabels
import KAM.III.RationalBrightTarget

noncomputable section
namespace KAM.III
open Finset Set

theorem rational_labelScale_bounds {P U T a w : ℝ} (hP : 0 < P)
    (_hU : 0 < U) (hU₀ : P^(0.5:ℝ) ≤ 2*U) (hU₁ : U ≤ P^(0.5:ℝ)) (hT : T=P^(0.5-a+w)) :
    P^(-a+w)/2 ≤ U*T/P ∧ U*T/P ≤ P^(-a+w) := by
  have hT₀ : 0 < T := by rw [hT]; positivity
  have H : P^(0.5:ℝ)*(T/P)=P^(-a+w) := by
    rw [hT,← mul_div_assoc,← Real.rpow_add hP]
    have h := Real.rpow_sub hP (0.5+(0.5-a+w)) 1
    rw [Real.rpow_one] at h
    rw [← h,show (0.5:ℝ)+(0.5-a+w)-1 = -a+w by ring]
  have h₀ := mul_le_mul_of_nonneg_right hU₀ (div_nonneg hT₀.le hP.le)
  have h₁ := mul_le_mul_of_nonneg_right hU₁ (div_nonneg hT₀.le hP.le)
  rw [H] at h₀ h₁
  exact ⟨by linarith only [h₀,show 2*U*(T/P)=2*(U*T/P) by ring],by simpa only [mul_div_assoc] using h₁⟩

theorem rational_small_label_size_lower {P U T a w : ℝ} {q : ℚ}
    (hP : 1 ≤ P) (hU : 0 < U)
    (hU₀ : P^(0.5:ℝ) ≤ 2*U) (hU₁ : U ≤ P^(0.5:ℝ)) (hT : T=P^(0.5-a+w))
    (ha : a ≤ 0.01458) (hw : w ≤ 0.00958) (hLate : 16 ≤ P^(0.0006:ℝ))
    (hq : (q.den:ℝ) ≤ P^(w+0.00012))
    (hDist : 1/(8*(q.den:ℝ)^2) ≤ |(q:ℝ)-P/U|) :
    P^(-(0.025:ℝ)) ≤ rationalLabelSize P U T q := by
  have hp := zero_lt_one.trans_le hP
  have hq₂ : (q.den:ℝ)^2 ≤ P^(2*(w+0.00012)) := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2).trans_eq
      (by rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,show (w+0.00012)*((2:ℕ):ℝ)=2*(w+0.00012) by norm_num; ring])
  have hInv : 1/(8*P^(2*(w+0.00012))) ≤ |(q:ℝ)-P/U| :=
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hq₂ (by norm_num))).trans hDist
  have h₀ := mul_le_mul (rational_labelScale_bounds hp hU hU₀ hU₁ hT).1 hInv
    (by positivity : 0 ≤ 1/(8*P^(2*(w+0.00012)))) (by rw [hT]; positivity)
  have H : P^(-a-w-0.00024)/16 ≤ rationalLabelSize P U T q := by
    refine (show P^(-a-w-0.00024)/16=(P^(-a+w)/2)*(1/(8*P^(2*(w+0.00012)))) by
      rw [show -a-w-0.00024=(-a+w)-2*(w+0.00012) by ring,Real.rpow_sub hp]
      ring).le.trans h₀
  refine le_trans ?_ H
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).2
  calc
    _ ≤ P^(-(0.025:ℝ))*P^(0.0006:ℝ) := mul_le_mul_of_nonneg_left hLate (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hp]; exact pow_order hP (by linarith)

end KAM.III
