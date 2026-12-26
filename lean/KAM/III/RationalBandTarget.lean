import KAM.III.RationalPlanLedger
import KAM.III.LedgerRationalCenter

noncomputable section
namespace KAM.III
open Polynomial

theorem rational_target_size {P U T : ℝ} (hP : 0 < P) (hU : 0 < U) (hT : 0 < T)
    (k : ℝ) (q : ℚ) :
    |rationalTarget P U k q| = (|k|/T)*rationalLabelSize P U T q := by
  unfold rationalTarget rationalLabelSize
  rw [abs_mul,abs_mul,abs_neg,abs_div,abs_of_pos hU,abs_of_pos hP]
  field_simp [hP.ne',hT.ne']

theorem rational_target_from_center {P U k r b E : ℝ}
    (hP : 0 < P) (hU : 0 < U) (hk : k ≠ 0)
    (h : |r-rationalCenter P U k b| ≤ E) :
    |rationalTarget P U k r-b| ≤ |k| *(U/P)*E := by
  have H : rationalTarget P U k r-b=(-k*(U/P))*(r-rationalCenter P U k b) := by
    unfold rationalTarget rationalCenter
    field_simp [hP.ne',hU.ne',hk]
    ring
  rw [H,abs_mul,abs_mul,abs_neg,abs_div,abs_of_pos hU,abs_of_pos hP]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem rational_band_hit_from_coarse {P U k r x C : ℝ} {b : ℝ → ℝ} {bc : ℝ[X]}
    (hP : 1 ≤ P) (hU : 0 < U) (hk : k ≠ 0) (hC : 0 ≤ C)
    (hScale : |k| *(U/P) ≤ C)
    (hCenter : |r-rationalCenter P U k (b x)| ≤ C*P^(-(0.189:ℝ)))
    (hCoarse : |b x-bc.eval x| ≤ P^(-(0.0255:ℝ)))
    (hLate : C^2+1 ≤ P^(0.0005:ℝ)) :
    |bc.eval x-rationalTarget P U k r| ≤ P^(-(0.025:ℝ)) := by
  have hp := zero_lt_one.trans_le hP
  have hA := (rational_target_from_center hp hU hk hCenter).trans
    (mul_le_mul_of_nonneg_right hScale (by positivity))
  have hB := (abs_sub_le (rationalTarget P U k r) (b x) (bc.eval x)).trans (add_le_add hA hCoarse)
  rw [abs_sub_comm] at hB
  refine hB.trans ?_
  calc
    _ ≤ (C^2+1)*P^(-(0.0255:ℝ)) := by
      have hh := mul_le_mul_of_nonneg_left (pow_order hP (by norm_num : -(0.189:ℝ) ≤ -0.0255)) (sq_nonneg C)
      nlinarith only [hh]
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_right hLate (Real.rpow_nonneg hp.le (-(0.0255:ℝ)))
      rw [← Real.rpow_add hp,show (0.0005:ℝ)+ -0.0255= -0.025 by norm_num] at H
      exact H

end KAM.III
