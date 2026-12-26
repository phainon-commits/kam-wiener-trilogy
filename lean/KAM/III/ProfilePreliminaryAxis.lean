import KAM.III.ProfileSawMean
import KAM.III.ProfileRealizationTruncate

/-! Identification and observation of the preliminary shear. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II KAM.III.History.Loud
open Wiener (X proj)
open scoped ContDiff

theorem preliminary_axis {rot C t a ε : ℝ} {D M : ℕ} (hD : 0 < D) (hε : 0 < ε)
    (hData : Assumptions rot 2 1 r 0) (reg : Shell.Regime rot 2 1 C r)
    (ht : 0 < t) (ht' : t ≤ Shell.small 2 C r) {F₀ : X} (hF : ‖F₀‖ ≤ t)
    (hEq : ∀ x : ℝ,
      preliminaryLift a ε D (x+rot)+preliminaryLift a ε D (x-rot)-2*preliminaryLift a ε D x =
        Shell.realForce (Jet.unpack r F₀) (preliminaryLift a ε D x)) :
    ∀ x : ℝ,
      |Shell.realLift (axis rot r 0 (proj M F₀)) x-preliminaryLift a ε D x| ≤
        Window.stripFactor r 0 1*((128*Real.pi)^2+1)*‖F₀-proj M F₀‖ := by
  have hContinuous : Continuous (preliminaryLift a ε D) :=
    continuous_id.add (continuous_const.mul ((smoothSaw_smooth hε 0).continuous.comp
      (continuous_const.mul continuous_id)))
  have hPeriod (x : ℝ) : preliminaryLift a ε D (x+1)=preliminaryLift a ε D x+1 := by
    unfold preliminaryLift
    rw [mul_add,mul_one,show smoothSaw ε ((D:ℝ)*x+D)=smoothSaw ε ((D:ℝ)*x) by
      simpa only [nsmul_one] using (smoothSaw_periodic ε).nsmul D ((D:ℝ)*x)]
    ring
  have hMean : displacementMean (preliminaryLift a ε D)=0 := by
    unfold displacementMean
    simp only [preliminaryLift,add_sub_cancel_left]
    rw [intervalIntegral.integral_const_mul,smoothSaw_scaled_zero_mean hε hD,mul_zero]
  have hId := genuine_lift hData reg (hF.trans ht') hContinuous hPeriod hEq
  have hNormalize : History.Loud.normalize (preliminaryLift a ε D) = preliminaryLift a ε D := by
    funext x
    change preliminaryLift a ε D (x-displacementMean (preliminaryLift a ε D)) = _
    rw [hMean,sub_zero]
  rw [hNormalize] at hId
  have hTail := window_actual_tail hData reg (window hData.irr M) ht ht' F₀ hF
  have hU := preliminary_eps_uniform hData (window hData.irr M)
  intro x
  rw [hId,abs_sub_comm]
  exact ((displacement_sup_of_norm (f:=F₀) (g:=proj M F₀) x).trans hTail).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (Window.stripFactor_pos hData).le)
      (norm_nonneg _))

end KAM.III.Profile
