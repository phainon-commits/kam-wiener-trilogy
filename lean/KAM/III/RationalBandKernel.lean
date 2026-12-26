import KAM.III.RationalActualGroup
import KAM.III.RationalPartCutoff

noncomputable section
namespace KAM.III
open Classical
open KAM.I.Strip Finset Set

theorem rational_band_kernel_exact {U ν : ℕ} (I : Cells.Arc U)
    (a : ℝ → ℝ) (u v Jd : Seq) (χ : ℝ → ℝ) (P L s z β l r : ℝ) :
    (∑ n ∈ physicalGrid U 0 l r,
      rationalSlopeMask u v U ν n s (P^(-β)) χ z *
        rationalNearKernel I a (Flow.liftJet u 0) v (0:Seq) Jd L ν n s z) =
      if z/(U:ℝ) ∈ I.overlap s then
        ((a (z+(U:ℝ)*s):ℂ)*a z)*rationalIntervalValue u v Jd χ P U ν z s L l r β
      else 0 := by
  classical
  have hzero (n : ℤ) : physicalCorrection (0:Seq) L U (z/U) ((ν:ℝ)/U) s n=0 := by
    unfold physicalCorrection
    simp [value,eval]
  by_cases hz : z/(U:ℝ)∈I.overlap s
  · rw [if_pos hz]
    unfold rationalIntervalValue
    dsimp only
    simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [rationalSlopeMask,rationalNearKernel,if_pos hz,hzero,add_zero]
    ring
  · simp [rationalNearKernel,hz]

theorem rational_band_kernel_bound {U ν : ℕ} (I : Cells.Arc U)
    {a : ℝ → ℝ} (ha : ∀ x, |a x| ≤ 1)
    (u v Jd : Seq) (χ : ℝ → ℝ) (P L s z β l r : ℝ) :
    ‖∑ n ∈ physicalGrid U 0 l r,
      rationalSlopeMask u v U ν n s (P^(-β)) χ z *
        rationalNearKernel I a (Flow.liftJet u 0) v (0:Seq) Jd L ν n s z‖ ≤
      ‖rationalIntervalValue u v Jd χ P U ν z s L l r β‖ := by
  rw [rational_band_kernel_exact]
  split
  · rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ (ha _) (abs_nonneg _) (ha _))
  · rw [norm_zero]
    exact norm_nonneg _

end KAM.III
