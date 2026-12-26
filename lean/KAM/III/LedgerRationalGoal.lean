import KAM.III.RationalSelectionBounds

noncomputable section
namespace KAM.III
open Finset

theorem rational_group_log_square {P w ε : ℝ} (hP : 1 ≤ P) (hε : 0 < ε) :
    (1+Real.log P)^2*P^(-w-ε) ≤
      (1+4/ε)^2*P^(-w-ε/2) := by
  have hp := zero_lt_one.trans_le hP
  have hε' : 0 < ε/4 := by positivity
  have hW := Real.one_le_rpow hP hε'.le
  have hlog := signed_log_budget hP hε'
  have hA : 1+Real.log P ≤ (1+4/ε)*P^(ε/4) := by
    have H : P^(ε/4)/(ε/4)=(4/ε)*P^(ε/4) := by ring
    rw [H] at hlog
    linarith only [hW,hlog]
  have hB := pow_le_pow_left₀ (by linarith [Real.log_nonneg hP] : 0 ≤ 1+Real.log P) hA 2
  calc
    _ ≤ ((1+4/ε)*P^(ε/4))^2*P^(-w-ε) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by
      rw [mul_pow,← Real.rpow_two (P^(ε/4)),← Real.rpow_mul hp.le,mul_assoc,← Real.rpow_add hp]
      congr 2
      ring

theorem paper_goal_average_budget {ι : Type*} {S : Finset ι} {F : ι → ℝ}
    {P w C residual : ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C)
    (hN : (S.card:ℝ) ≤ C*(1+Real.log P)^2)
    (hF : ∀ i ∈ S, F i ≤ C*P^(-w-0.00020))
    (hR : residual ≤ C*P^(-w-0.00012)) :
    residual+(∑ i ∈ S, F i) ≤ (C+C^2*(1+4/(0.00020:ℝ))^2)*P^(-w-0.00008) := by
  have hA : C*P^(-w-0.00012) ≤ C*P^(-w-0.00008) :=
    mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) hC
  have hG : (∑ i ∈ S, F i) ≤ C^2*(1+4/(0.00020:ℝ))^2*P^(-w-0.00008) := by
    calc
      _ ≤ (S.card:ℝ)*(C*P^(-w-0.00020)) := by
        simpa using (sum_le_sum (s := S) hF)
      _ ≤ (C*(1+Real.log P)^2)*(C*P^(-w-0.00020)) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = C^2*((1+Real.log P)^2*P^(-w-0.00020)) := by ring
      _ ≤ C^2*((1+4/(0.00020:ℝ))^2*P^(-w-0.00020/2)) :=
        mul_le_mul_of_nonneg_left (rational_group_log_square hP (by norm_num)) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)
  exact (add_le_add (hR.trans hA) hG).trans_eq (by ring)

end KAM.III
