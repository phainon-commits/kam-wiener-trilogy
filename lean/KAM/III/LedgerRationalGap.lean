import KAM.III.LedgerRationalBands
import KAM.III.RationalCandidate

noncomputable section
namespace KAM.III

theorem rational_first_gap {P U W C a w ν μ : ℝ} (hP : 1 ≤ P) (_hU : 0 < U)
    (hU' : P^(0.5:ℝ) ≤ 2*U) (hC : 0 < C) (hν : ν=P^μ)
    (hW : W=P^(0.5-a+w)) (ha : a ≤ 0.01458) (hw : 0 ≤ w) (hμ : μ ≤ 0.156)
    (hLarge : 32*C < P^(0.0194:ℝ)) :
    4*P^(-(0.19:ℝ)) < ((U/ν)*(W/(4*C)))/P := by
  have hp := zero_lt_one.trans_le hP
  have hν₀ : 0 < ν := by rw [hν]; positivity
  have hW₀ : 0 < W := by rw [hW]; positivity
  have hScale : P^(-a+w)/2 ≤ (U*W/P) := by
    have H := mul_le_mul_of_nonneg_right hU' (show 0 ≤ W/P by positivity)
    rw [show P^(0.5:ℝ)*(W/P)=P^(-a+w) by
      rw [hW,← mul_div_assoc,← Real.rpow_add hp]
      have h := Real.rpow_sub hp (0.5+(0.5-a+w)) 1
      rw [Real.rpow_one] at h
      rw [← h,show (0.5:ℝ)+(0.5-a+w)-1 = -a+w by ring]] at H
    linarith only [H,show 2*U*(W/P)=2*(U*W/P) by ring]
  have hGap : P^(-a+w-μ)/(8*C) ≤ ((U/ν)*(W/(4*C)))/P := by
    calc
      _ = (P^(-a+w)/2)/(ν*(4*C)) := by rw [hν,Real.rpow_sub hp]; ring
      _ ≤ (U*W/P)/(ν*(4*C)) := div_le_div_of_nonneg_right hScale (by positivity)
      _ = _ := by ring
  refine lt_of_lt_of_le ?_ hGap
  apply (lt_div_iff₀ (by positivity : 0 < 8*C)).2
  calc
    _ = (32*C)*P^(-(0.19:ℝ)) := by ring
    _ < P^(0.0194:ℝ)*P^(-(0.19:ℝ)) := mul_lt_mul_of_pos_right hLarge (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hp]; exact pow_order hP (by linarith)

theorem rational_fine_gap {P a w C d : ℝ} {r q : ℚ} (hP : 1 ≤ P) (hC : 0 < C)
    (ha : a ≤ 0.01458) (hw : w ≤ 0.00958)
    (hr : (r.den:ℝ) ≤ P^(w+0.00012)) (hq : (q.den:ℝ) ≤ P^(w+0.00012))
    (hne : r ≠ q) (hScale : P^(-a+w)/C ≤ d)
    (hLarge : 2*C < P^(0.00059:ℝ)) :
    2*P^(-(0.025:ℝ)) < d*|(r:ℝ)-(q:ℝ)| := by
  have hp := zero_lt_one.trans_le hP
  have hden : 0 < (r.den:ℝ)*(q.den:ℝ) :=
    mul_pos (Nat.cast_pos.mpr r.den_pos) (Nat.cast_pos.mpr q.den_pos)
  have H : 1/P^(2*w+0.00024) ≤ |(r:ℝ)-(q:ℝ)| := by
    apply le_trans _ (rational_separation hne)
    refine one_div_le_one_div_of_le hden ?_
    rw [show 2*w+0.00024=(w+0.00012)+(w+0.00012) by ring,Real.rpow_add hp]
    exact mul_le_mul hr hq (Nat.cast_nonneg _) (by positivity)
  have hD : P^(-a-w-0.00024)/C ≤ d*|(r:ℝ)-(q:ℝ)| := by
    refine (show P^(-a-w-0.00024)/C=(P^(-a+w)/C)*(1/P^(2*w+0.00024)) by
      rw [show -a-w-0.00024=(-a+w)-(2*w+0.00024) by ring,Real.rpow_sub hp]
      ring).le.trans (mul_le_mul hScale H (by positivity)
        ((div_nonneg (Real.rpow_nonneg hp.le _) hC.le).trans hScale))
  refine lt_of_lt_of_le ?_ hD
  apply (lt_div_iff₀ hC).2
  calc
    _ = (2*C)*P^(-(0.025:ℝ)) := by ring
    _ < P^(0.00059:ℝ)*P^(-(0.025:ℝ)) := mul_lt_mul_of_pos_right hLarge (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hp]; exact pow_order hP (by linarith)

end KAM.III
