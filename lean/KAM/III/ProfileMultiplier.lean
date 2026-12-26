import KAM.III.ProfileCertificateData

/-! The positive trigonometric multiplier of the upper certificate. -/
noncomputable section
namespace KAM.III.Profile.Certificate

theorem p_nonneg (n : ℕ) : 0 ≤ p n := by
  unfold p
  positivity

def multiplier : ℝ → ℝ := fun x =>
  1+2*∑ n ∈ Finset.range 12, (p (n+1):ℝ)*Real.cos (2*Real.pi*(n+1)*x)

def multiplierDeviation : ℝ := 2*∑ n ∈ Finset.range 12, (p (n+1):ℝ)

theorem multiplier_continuous : Continuous multiplier := by
  unfold multiplier
  exact continuous_const.add (continuous_const.mul (continuous_finsetSum _ (fun n _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))))

theorem multiplier_deviation : multiplierDeviation = 0.462335454888 := by
  unfold multiplierDeviation
  norm_num [Finset.sum_range_succ,p,coefficients]

theorem multiplier_bound (x : ℝ) : |multiplier x-1| ≤ multiplierDeviation := by
  have h (n : ℕ) : |(p (n+1):ℝ)*Real.cos (2*Real.pi*(n+1)*x)| ≤ (p (n+1):ℝ) := by
    have hn : 0 ≤ (p (n+1):ℝ) := by exact_mod_cast p_nonneg (n+1)
    rw [abs_mul,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) hn).trans_eq
      (mul_one _)
  unfold multiplier multiplierDeviation
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n _ => h n))) (by norm_num)

theorem multiplier_positive (x : ℝ) : 0 < multiplier x := by
  have h := (abs_le.mp (multiplier_bound x)).1
  rw [multiplier_deviation] at h
  linarith

end KAM.III.Profile.Certificate
