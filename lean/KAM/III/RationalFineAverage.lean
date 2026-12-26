import KAM.III.RationalFineGroupCharge
import KAM.III.LedgerRationalGoal

noncomputable section
namespace KAM.III
open Finset

theorem rational_fine_error_groups {ι : Type*} {P w A B : ℝ} (T : Finset ι)
    (hP : 1 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : (T.card:ℝ) ≤ A*(1+Real.log P)^2) (E : ι → ℝ)
    (hE : ∀ t ∈ T, E t ≤ B*P^(-w-0.00027)) :
    ∑ t ∈ T, E t ≤ (A*B*(1+4/(0.00027:ℝ))^2)*P^(-w-0.00012) := by
  calc
    _ ≤ (T.card:ℝ)*(B*P^(-w-0.00027)) := by
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hE
    _ ≤ (A*(1+Real.log P)^2)*(B*P^(-w-0.00027)) := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = (A*B)*((1+Real.log P)^2*P^(-w-0.00027)) := by ring
    _ ≤ (A*B)*((1+4/(0.00027:ℝ))^2*P^(-w-0.00027/2)) :=
      mul_le_mul_of_nonneg_left (rational_group_log_square hP (by norm_num)) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)

theorem rational_uniform_lag_error {D : ℕ} (hD : 0 < D) {E : ℝ} (hE : 0 ≤ E)
    (f : ℕ → ℝ) (hf : ∀ ν ∈ Ico 1 D, f ν ≤ E) :
    (∑ ν ∈ Ico 1 D, f ν)/(D:ℝ) ≤ E := by
  have H : ((Ico 1 D).card:ℝ) ≤ D := by
    rw [Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le ..)
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  refine div_le_of_le_mul₀ hD'.le hE ?_
  simpa only [sum_const,nsmul_eq_mul,mul_comm E (D:ℝ)] using
    (sum_le_sum hf).trans (by simpa only [sum_const,nsmul_eq_mul,mul_comm (D:ℝ) E] using
      mul_le_mul_of_nonneg_right H hE : (∑ _ ∈ Ico 1 D, E) ≤ E*(D:ℝ))

end KAM.III
