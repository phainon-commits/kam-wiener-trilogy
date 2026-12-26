import KAM.III.ProfileDualMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Anchor two dual phases by translation and multiplication by a unit. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

theorem phase_weight_pos (j : ℤ) : 0 < w j := by
  have hG := golden_bounds
  unfold w
  apply inv_pos.mpr
  apply sq_pos_of_ne_zero
  intro h
  have h' : (j:ℝ) = golden := sub_eq_zero.mp h
  have h₁ : 0 < j := by exact_mod_cast (show (0:ℝ) < (j:ℝ) by linarith)
  have h₂ : j < 1 := by exact_mod_cast (show (j:ℝ) < (1:ℝ) by linarith)
  omega

theorem unit_is_wave {z : ℂ} (hz : ‖z‖ = 1) : ∃ x : ℝ, wave 1 x = z := by
  let x := (Complex.log z).im/(2*Real.pi)
  refine ⟨x,?_⟩
  have he : z ≠ 0 := by intro h; simp [h] at hz
  have hr : (Complex.log z).re = 0 := by rw [Complex.log_re,hz,Real.log_one]
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlog : mode 1*(x:ℂ) = Complex.log z := by
    have ht := Complex.re_add_im (Complex.log z)
    rw [hr,Complex.ofReal_zero,zero_add] at ht
    rw [← ht]
    unfold mode x
    push_cast
    norm_num
    field_simp [show (Real.pi:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hp]
  rw [wave,hlog,Complex.exp_log he]

theorem phase_anchors {u : Seq} (hu : ∀ j, ‖u j‖ = w j) :
    ∃ v : Seq, (∀ j, ‖v j‖ = w j) ∧ v 0 = (w 0:ℂ) ∧ v 1 = -(W:ℂ) ∧
      dualVal v = dualVal u := by
  let a := fun j => u j/(w j:ℂ)
  have ha (j) : ‖a j‖ = 1 := by
    unfold a
    rw [norm_div,hu,Complex.norm_real,Real.norm_of_nonneg (weight_nonneg _),div_self (phase_weight_pos j).ne']
  have hu' (j) : u j = (w j:ℂ)*a j := by
    unfold a
    have he : (w j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (phase_weight_pos j).ne'
    field_simp
  let z := -(a 0*conj (a 1))
  have hz : ‖z‖ = 1 := by simp [z,ha]
  obtain ⟨y,hy⟩ := unit_is_wave hz
  let v : Seq := fun j => conj (a 0) * wave j y * u j
  have hunit (j : ℤ) : a j*conj (a j) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    norm_num
  refine ⟨v,fun j => by simp [v,ha,hu,wave_real],?_,?_,?_⟩
  · change conj (a 0)*wave 0 y*u 0 = _
    rw [wave_zero_mode,mul_one,hu' 0]
    linear_combination (w 0:ℂ)*(hunit 0)
  · change conj (a 0)*wave 1 y*u 1 = _
    rw [hy,hu' 1]
    unfold z
    change conj (a 0)*(-(a 0*conj (a 1)))*((W:ℂ)*a 1) = _
    calc
      _ = -(W:ℂ)*(a 0*conj (a 0))*(a 1*conj (a 1)) := by ring
      _ = _ := by rw [hunit,hunit,mul_one,mul_one]
  · have hEval (x : ℝ) : eval v x = conj (a 0)*eval u (x+y) := by
      unfold eval
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      dsimp only [v]
      have he : wave j (x+y:ℝ) = wave j x*wave j y := by
        rw [Complex.ofReal_add]
        simp only [wave,mul_add,Complex.exp_add]
      rw [Complex.ofReal_add] at he
      rw [he]
      ring
    have hp : Function.Periodic (fun x : ℝ => ‖eval u x‖) 1 := by
      intro x
      unfold eval
      simp only [Complex.ofReal_add,Complex.ofReal_one,KAM.II.wave_period_lag]
    unfold dualVal
    simp_rw [hEval,norm_mul,Complex.norm_conj,ha,one_mul]
    simp_rw [← Complex.ofReal_add]
    let F : ℝ → ℝ := fun t => ‖eval u t‖
    change (∫ x in (0:ℝ)..1, F (x+y)) = (∫ x in (0:ℝ)..1, F x)
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ),hp.intervalIntegral_add_eq y 0,zero_add]

end KAM.III.Profile.Certificate


