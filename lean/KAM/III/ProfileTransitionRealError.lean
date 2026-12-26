import KAM.III.ProfileTransitionConvolutionBudget
import KAM.III.ProfileFinite

/-! Passing real-phase errors to retained Fourier coefficients. -/
noncomputable section
namespace KAM.III.Profile

theorem phase_error_coefficient (p : Phase) (f : ℝ → ℂ) (R : ℝ → ℝ)
    (hf : Continuous f) (hR : Continuous R) (hmag : ∀ x, ‖f x‖ ≤ 1)
    (P j : ℤ) {e : ℝ} (hRbound : ∀ y, |R y| ≤ e) :
    ‖unitCoeff (fun y => f y*Complex.exp (((p.val ((P:ℝ)*y)+R y:ℝ):ℂ)*Complex.I)) j -
      unitCoeff (fun y => phaseExp p ((P:ℝ)*y)*f y) j‖ ≤ e := by
  let v := fun y => p.val ((P:ℝ)*y)
  let g := fun y => phaseExp p ((P:ℝ)*y)*f y
  let F := fun y => f y*Complex.exp (((v y+R y:ℝ):ℂ)*Complex.I)
  have hv : Continuous v := p.continuous.comp (continuous_const.mul continuous_id)
  have hc (φ : ℝ → ℝ) (hφ : Continuous φ) :
      Continuous (fun y => Complex.exp ((φ y:ℂ)*Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hφ).mul continuous_const)
  have hF : Continuous F := hf.mul (hc _ (hv.add hR))
  have hg : Continuous g := (hc _ hv).mul hf
  apply coeff_perturb hF hg e _ j
  intro y
  change ‖f y*Complex.exp (((v y+R y:ℝ):ℂ)*Complex.I) -
    Complex.exp ((v y:ℂ)*Complex.I)*f y‖ ≤ e
  rw [mul_comm (Complex.exp _) (f y),← mul_sub,norm_mul]
  have h := radians_lipschitz (v y+R y) (v y)
  rw [add_sub_cancel_left] at h
  exact (mul_le_mul (hmag y) (h.trans (hRbound y)) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

end KAM.III.Profile
