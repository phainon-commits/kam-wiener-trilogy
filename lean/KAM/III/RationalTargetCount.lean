import KAM.III.RationalTargetScale
import KAM.III.RationalBrightCenter

noncomputable section
namespace KAM.III
open KAM.I.Strip Set Finset

theorem rational_dyadic_target_count {P U T a w C k : ℝ} {S : Finset ℚ} {g : ℤ×ℤ}
    (hP : 1 < P) (hU : 0 < U) (hT : 0 < T)
    (hC : 40 ≤ C) (ha : a ≤ 0.01458)
    (hk : |k| ≤ 20*T) (hkL : P^(-a+w)/4 ≤ |k| *(U/P))
    (hSize : ∀ q ∈ S, 0 < rationalLabelSize P U T q)
    (hGroup : ∀ q ∈ S, rationalLabelGroup P U T q=g) :
    (S.card:ℝ) ≤ (2*(16*C)^2+2)*
      P^(max 0 (rationalBinExp P g.2+0.01458-w+2*rationalBinExp P g.1)) := by
  let γ := rationalBinExp P g.1
  let σ := rationalBinExp P g.2
  let Q := 2*P^γ
  let D := |k| *(U/P)/Q^2
  have hp := zero_lt_one.trans hP
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hk₀ : k ≠ 0 := by intro h; simp [h] at hkL; exact (Real.rpow_pos_of_pos hp _).not_ge (by linarith)
  have hD : 0 < D := by dsimp [D]; positivity
  have hB (q : ℚ) (hq : q∈S) : |rationalTarget P U k q| ≤ (16*C)*P^σ := by
    have H := (rational_plan_label_dyadic hP q (hSize q hq)).2.2.2
    rw [hGroup q hq] at H
    change rationalLabelSize P U T q < 2*P^σ at H
    rw [rational_target_size hp hU hT]
    refine (mul_le_mul ((div_le_iff₀ hT).2 hk) H.le (hSize q hq).le (by norm_num)).trans ?_
    have hC' : (40:ℝ) ≤ 16*C := by linarith only [hC]
    calc
      20*(2*P^σ) = 40*P^σ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hp.le σ)
  have hDen (q : ℚ) (hq : q∈S) : (q.den:ℝ) ≤ Q := by
    have H := (rational_plan_label_dyadic hP q (hSize q hq)).2.1.le
    rw [hGroup q hq] at H
    exact H
  have hD' : P^(-(0.01458:ℝ)+w-2*γ)/(16*C) ≤ D := by
    have H : P^(-a+w)/4/Q^2 = P^(-a+w-2*γ)/16 := by
      have hQ₂ : Q^2=4*P^(2*γ) := by
        have hPγ : (P^γ)^2=P^(2*γ) := by
          rw [← Real.rpow_two,← Real.rpow_mul hp.le,mul_comm γ]
        dsimp [Q]
        rw [mul_pow,hPγ]
        norm_num
      rw [hQ₂,Real.rpow_sub hp]
      ring
    refine le_trans ?_ ((le_of_eq H.symm).trans (div_le_div_of_nonneg_right hkL (by positivity)))
    have hc : 1 ≤ C := by linarith
    refine div_le_div₀ (by positivity) (pow_order hP.le (by linarith)) (by norm_num) (by linarith)
  exact rational_target_count hP.le hD (by linarith) hB
    (fun q hq r hr hn => rational_target_separation hp hU hk₀ hQ (hDen q hq) (hDen r hr) hn) hD'

end KAM.III
