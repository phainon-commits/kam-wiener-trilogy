import KAM.III.RationalReciprocal
import KAM.III.RationalChordGeometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace KAM.III
open Set

def rationalCutoff (x : ℝ) := Real.smoothTransition ((4-x^2)/3)

theorem rationalCutoff_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) rationalCutoff := by
  unfold rationalCutoff
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

theorem rationalCutoff_range (x : ℝ) : rationalCutoff x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem rationalCutoff_one {x : ℝ} (hx : |x| ≤ 1) : rationalCutoff x=1 := by
  apply Real.smoothTransition.one_of_one_le
  have H := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at H
  linarith

theorem rationalCutoff_zero {x : ℝ} (hx : 2 ≤ |x|) : rationalCutoff x=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 2
  rw [sq_abs] at H
  linarith

theorem rationalCutoff_hasDeriv (x : ℝ) : HasDerivAt rationalCutoff (deriv rationalCutoff x) x :=
  (rationalCutoff_smooth.differentiable (by norm_num) x).hasDerivAt

theorem rationalCutoff_deriv_continuous : Continuous (deriv rationalCutoff) :=
  rationalCutoff_smooth.continuous_deriv (by norm_num)

theorem rationalCutoff_analytic_data :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |rationalCutoff x| ≤ 1) ∧
      (∀ x, |deriv rationalCutoff x| ≤ K) ∧
      (∀ x y, |rationalCutoff x-rationalCutoff y| ≤ K*|x-y|) := by
  have hA := rationalCutoff_deriv_continuous.abs
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-3:ℝ)≤3)) hA.continuousOn
  let K := |deriv rationalCutoff z|
  have hB (x : ℝ) : |deriv rationalCutoff x| ≤ K := by
    by_cases hx : x ∈ Icc (-3:ℝ) 3
    · exact hmax hx
    · have hX : 2 < |x| := by
        by_contra! h
        exact hx (by
          have H := abs_le.mp h
          exact ⟨by linarith [H.1],by linarith [H.2]⟩)
      rw [rational_cutoff_const_deriv rationalCutoff_hasDeriv (fun t ht => rationalCutoff_zero ht) hX,abs_zero]
      exact abs_nonneg _
  exact ⟨K,abs_nonneg _,fun x => by simpa only [abs_of_nonneg (rationalCutoff_range x).1] using
    (rationalCutoff_range x).2,hB,
    fun x y => rational_lipschitz_of_deriv rationalCutoff_hasDeriv hB y x⟩

end KAM.III
