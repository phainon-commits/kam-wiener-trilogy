import KAM.III.ProfileTransitionColumn

/-! Integrated signed columns retain a relative Wiener budget. -/
noncomputable section
namespace KAM.III.Profile
open MeasureTheory

theorem integrated_column_budget {ι : Type*} (S : Finset ℤ) (J : Finset ι)
    (A : ι → ℝ → ℤ → ℂ) (mass : ι → ℝ) {M : ℝ}
    (hm : ∀ j ∈ J, 0 ≤ mass j)
    (hcont : ∀ j ∈ J, ∀ n ∈ S, Continuous (fun x => A j x n))
    (hcost : ∀ j ∈ J, ∀ x ∈ Set.Icc 0 (mass j),
      (∑ n ∈ S, KAM.I.Wiener.weight s n * ‖A j x n‖) ≤ M) :
    (∑ n ∈ S, KAM.I.Wiener.weight s n * ‖∑ j ∈ J, ∫ x in (0:ℝ)..mass j, A j x n‖) ≤
      M * (∑ j ∈ J, mass j) := by
  let W := fun n => KAM.I.Wiener.weight s n
  have hW (n) : 0 ≤ W n := (KAM.I.Wiener.weight_pos s n).le
  have h1 : (∑ n ∈ S, W n * ‖∑ j ∈ J, ∫ x in (0:ℝ)..mass j, A j x n‖) ≤
      ∑ n ∈ S, ∑ j ∈ J, W n * ∫ x in (0:ℝ)..mass j, ‖A j x n‖ := by
    apply Finset.sum_le_sum
    intro n _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hW n)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj =>
      intervalIntegral.norm_integral_le_integral_norm (hm j hj)))
  have h2 (j) (hj : j ∈ J) :
      (∑ n ∈ S, W n * ∫ x in (0:ℝ)..mass j, ‖A j x n‖) ≤ M*mass j := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum (fun n hn =>
      ((hcont j hj n hn).norm.const_mul (W n)).intervalIntegrable _ _)]
    have hs := (continuous_finsetSum S (fun n hn => (hcont j hj n hn).norm.const_mul (W n)))
    have hi := intervalIntegral.integral_mono_on (μ:=volume) (hm j hj) (hs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (hcost j hj)
    simpa [intervalIntegral.integral_const,mul_comm] using hi
  exact h1.trans (by
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_le_sum h2)

end KAM.III.Profile

