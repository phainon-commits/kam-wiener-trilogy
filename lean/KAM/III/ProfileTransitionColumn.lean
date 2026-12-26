import KAM.III.ProfileTransitionRows
import KAM.III.ProfileDerivative

/-! Fourier derivative identity for the fast signed column. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip KAM.II.Packet MeasureTheory

theorem lifted_column_fourier (h h' : ℝ → ℝ) (hh : ∀ x, HasDerivAt h (h' x) x)
    (hc : Continuous h') (hper : h 1 = h 0+1) {F : ℝ} (hF : ∀ x, |h' x-1| ≤ F)
    (i j : ℤ) :
    |((i-j:ℤ):ℝ)| *‖unitCoeff (fun x => wave j (h x)) i‖ ≤ |(j:ℝ)| *F := by
  let G : ℝ → ℂ := fun x => wave j (h x)*wave (-i) x
  let E : ℝ → ℂ := fun x => G x*(mode j*((h' x-1:ℝ):ℂ))
  have hG (x : ℝ) : HasDerivAt G (mode (j-i)*G x+E x) x := by
    have h₁ := ((ofReal_deriv (hh x)).const_mul (mode j)).cexp
    have h₂ := (KAM.II.wave_deriv_lag (-i) (x:ℂ)).comp_ofReal
    convert h₁.mul h₂ using 1 <;> first | rfl | (dsimp [E,G,wave,mode]; push_cast; ring)
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have hEc : Continuous E :=
    hGc.mul (continuous_const.mul (Complex.continuous_ofReal.comp (hc.sub continuous_const)))
  have hperiod : G 1 = G 0 := by
    unfold G
    rw [hper]
    push_cast
    have hw : wave j ((h 0:ℂ)+1) = wave j (h 0)*wave j 1 := by
      simp only [wave,mul_add,Complex.exp_add]
    simp only [hw,wave_one,wave_zero,mul_one]
  have h₀ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun x _ => hG x) (((hGc.const_mul (mode (j-i))).add hEc).intervalIntegrable _ _)
  rw [hperiod,sub_self,intervalIntegral.integral_add ((hGc.const_mul _).intervalIntegrable _ _)
    (hEc.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at h₀
  have hE (x : ℝ) : ‖E x‖ ≤ (2*Real.pi)*(|(j:ℝ)| *F) := by
    have h : ‖G x‖ = 1 := by simp [G,wave_real]
    simp only [E,norm_mul,h,one_mul,norm_mode,Complex.norm_real,Real.norm_eq_abs]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF x) (by positivity)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=E) (C:=(2*Real.pi)*(|(j:ℝ)| *F)) (fun x _ => hE x)
  have he : (∫ x in (0:ℝ)..1, E x) = -(mode (j-i)*(∫ x in (0:ℝ)..1, G x)) :=
    eq_neg_of_add_eq_zero_right h₀
  rw [he,norm_neg,norm_mul,norm_mode,Int.cast_sub,abs_sub_comm (j:ℝ)] at hI
  apply (mul_le_mul_iff_right₀ (show 0 < 2*Real.pi by positivity)).1
  simpa [G,unitCoeff,mul_assoc] using hI

end KAM.III.Profile







