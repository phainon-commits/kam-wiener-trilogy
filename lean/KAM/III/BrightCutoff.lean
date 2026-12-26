import KAM.III.RationalReciprocal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import KAM.III.CellSmooth

/-! Smooth radial cutoff for the physical curvature layers. -/
noncomputable section
namespace KAM.III.Bright
open Set

def χ (x : ℝ) : ℝ := Real.smoothTransition ((x^2-4)/5)

theorem cutoff_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) χ := by
  unfold χ
  have hi : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => (x^2-4)/5) :=
    (((contDiff_id.pow 2).sub contDiff_const).div_const 5)
  exact (Real.smoothTransition.contDiff (n:=⊤)).comp hi

theorem cutoff_range (x : ℝ) : χ x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem cutoff_zero {x : ℝ} (hx : |x| ≤ 2) : χ x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h
  linarith

theorem cutoff_one {x : ℝ} (hx : 3 ≤ |x|) : χ x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hx 2
  rw [sq_abs] at h
  linarith

theorem cutoff_abs_mono {x y : ℝ} (hxy : |x| ≤ |y|) : χ x ≤ χ y := by
  apply Real.smoothTransition.monotone
  have h := pow_le_pow_left₀ (abs_nonneg x) hxy 2
  simp only [sq_abs] at h
  linarith

theorem cutoff_hasDeriv (x : ℝ) : HasDerivAt χ (deriv χ x) x :=
  (cutoff_smooth.differentiable (by norm_num) x).hasDerivAt

theorem cutoff_deriv_continuous : Continuous (deriv χ) :=
  cutoff_smooth.continuous_deriv (by norm_num)

theorem cutoff_deriv_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ x, |deriv χ x| ≤ K := by
  obtain ⟨z,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-4:ℝ)≤4)) cutoff_deriv_continuous.abs.continuousOn
  refine ⟨1+|deriv χ z|,by linarith [abs_nonneg (deriv χ z)],?_⟩
  intro x
  by_cases hx : x ∈ Icc (-4:ℝ) 4
  · exact (hmax hx).trans (by linarith)
  · have hx' : 3 < |x| := by
      by_contra! h
      exact hx ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
    have hd (u : ℝ) : HasDerivAt (fun t => 1-χ t) (-deriv χ u) u :=
      by
        change HasDerivAt ((fun _ : ℝ => (1:ℝ)) - χ) (-deriv χ u) u
        rw [← zero_sub]
        exact (hasDerivAt_const u (1:ℝ)).sub (cutoff_hasDeriv u)
    have hz' := rational_cutoff_const_deriv hd (fun t ht => by rw [cutoff_one ht,sub_self]) hx'
    have hd' : deriv χ x = 0 := neg_eq_zero.mp hz'
    rw [hd',abs_zero]
    positivity

end KAM.III.Bright
