import KAM.III.ProfileDualMax
import KAM.III.ProfileTail

/-! A finite square-root certificate for a lower bound on the dual value. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

theorem dual_lower_square_residual {S : Finset ℤ} (f u : Seq) (hu : ∀ j, ‖u j‖ ≤ w j)
    (g : ℝ → ℂ) (hg : ∀ x, ‖g x‖ = 1)
    {c E : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : ℝ, ‖(c:ℂ)*g x*poly S f x*poly S f x-eval u x‖ ≤ E) :
    c*(∑ j ∈ S, ‖f j‖^2)-E ≤ K := by
  let H := fun x : ℝ => poly S f x
  have hH : Continuous H := poly_continuous S f
  have hUc := (dual_mem hu).continuous_eval le_rfl
  have hpoint (x : ℝ) : c*‖H x‖^2-E ≤ ‖eval u x‖ := by
    have he := norm_sub_norm_le ((c:ℂ)*g x*H x*H x) (eval u x)
    rw [norm_mul,norm_mul,norm_mul,hg,mul_one,Complex.norm_real,Real.norm_of_nonneg hc,
      mul_assoc,← pow_two] at he
    linarith only [he,h x]
  have hi := intervalIntegral.integral_mono_on (a:=(0:ℝ)) (b:=1) (μ:=volume) zero_le_one
    ((((hH.norm.pow 2).const_mul c).sub continuous_const).intervalIntegrable _ _)
    (hUc.norm.intervalIntegrable _ _)
    (fun x _ => hpoint x)
  have hp := poly_parseval S f
  have he (x : ℝ) : poly S f x*conj (poly S f x) = (‖H x‖^2:ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  have hpreal : (∫ x in (0:ℝ)..1, ‖H x‖^2) = ∑ j ∈ S, ‖f j‖^2 := by
    have hh : (∫ x in (0:ℝ)..1, ((‖H x‖^2:ℝ):ℂ)) =
        Complex.ofReal (∫ x in (0:ℝ)..1, ‖H x‖^2) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm ((hH.norm.pow 2).intervalIntegrable (μ:=volume) 0 1)
    simp_rw [he] at hp
    rw [hh] at hp
    exact Complex.ofReal_injective hp
  change (∫ x in (0:ℝ)..1, c*‖H x‖^2-E) ≤ dualVal u at hi
  rw [intervalIntegral.integral_sub (f:=fun x => c*‖H x‖^2) (g:=fun _ => E)
    (((hH.norm.pow 2).const_mul c).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,hpreal,
    intervalIntegral.integral_const] at hi
  simp only [sub_zero,one_smul] at hi
  exact hi.trans (dual_le_K hu)

end KAM.III.Profile.Certificate




