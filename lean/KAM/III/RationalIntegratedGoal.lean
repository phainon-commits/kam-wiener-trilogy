import KAM.III.RationalPairedGoal
import KAM.III.RationalCutoffUniform

noncomputable section
namespace KAM.III
open Set Finset MeasureTheory intervalIntegral

theorem paper_goal_integrated {ι : Type*} {D : ℕ} {P w C₀ C₁ : ℝ}
    (hD : 0 < D) (hP : 1 ≤ P) (hC₀ : 0 ≤ C₀)
    (νs : Finset ℕ) (blocks : ℕ → Finset ι)
    (f : ℕ → ι → ℝ → ℂ) (corr discard : ℕ → ℝ)
    (hInt : ∀ ν ∈ νs, ∀ i ∈ blocks ν, IntervalIntegrable (f ν i) volume 0 1)
    (hCorr : ∀ ν ∈ νs, P*corr ν ≤ discard ν+∑ i ∈ blocks ν, ‖∫ z in (0:ℝ)..1, f ν i z‖)
    (hErr : (∑ ν ∈ νs, discard ν)/(D:ℝ) ≤ C₀*P^(-w-0.00012))
    (hGroups : ∀ z ∈ Icc (0:ℝ) 1,
      (∑ ν ∈ νs, ∑ i ∈ blocks ν, ‖f ν i z‖)/(D:ℝ) ≤ C₁*P^(-w-0.00008)) :
    (∑ ν ∈ νs, P*corr ν)/(D:ℝ) ≤ (C₀+C₁)*P^(-w-0.00008) := by
  let F := fun ν z => ∑ i ∈ blocks ν, ‖f ν i z‖
  have hF (ν : ℕ) (hν : ν ∈ νs) : IntervalIntegrable (F ν) volume 0 1 :=
    by
      rw [show F ν = ∑ i ∈ blocks ν, fun z => ‖f ν i z‖ from by
        funext z
        simp [F]]
      exact IntervalIntegrable.sum (blocks ν) (fun i hi => (hInt ν hν i hi).norm)
  have hU (ν : ℕ) (hν : ν ∈ νs) :
      P*corr ν ≤ discard ν+∫ z in (0:ℝ)..1, F ν z := by
    refine (hCorr ν hν).trans ?_
    apply add_le_add le_rfl
    rw [show (∫ z in (0:ℝ)..1, F ν z) = ∑ i ∈ blocks ν, ∫ z in (0:ℝ)..1, ‖f ν i z‖ from
      intervalIntegral.integral_finsetSum (fun i hi => (hInt ν hν i hi).norm)]
    exact sum_le_sum (fun i _ => intervalIntegral.norm_integral_le_integral_norm zero_le_one)
  have hDp : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hT := div_le_div_of_nonneg_right (sum_le_sum (s := νs) hU) hDp.le
  rw [sum_add_distrib,add_div,← intervalIntegral.integral_finsetSum hF] at hT
  refine hT.trans ?_
  have hI : IntervalIntegrable (fun z => (∑ ν ∈ νs, F ν z)/(D:ℝ)) volume 0 1 :=
    by simpa only [Finset.sum_apply] using (IntervalIntegrable.sum νs hF).div_const (D:ℝ)
  have hBound := intervalIntegral.integral_mono_on zero_le_one hI
    (continuous_const.intervalIntegrable _ _) hGroups
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const,sub_zero,one_smul] at hBound
  have hErr' : (∑ ν ∈ νs, discard ν)/(D:ℝ) ≤ C₀*P^(-w-0.00008) :=
    hErr.trans (mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) hC₀)
  exact (add_le_add hErr' hBound).trans_eq (by ring)

end KAM.III
