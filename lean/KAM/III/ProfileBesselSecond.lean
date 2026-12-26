import KAM.III.ProfileBesselDerivative

/-! The second derivative bounds on the one-harmonic amplitude interval. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory

theorem harmonic_square_integral : (∫ x in (0:ℝ)..1, harmonic x^2) = 1/2 := by
  have hcos (x : ℝ) : harmonic x^2 = 1/2+(wave 2 x).re/2 := by
    unfold harmonic
    rw [Real.cos_sq]
    have he : (wave 2 x).re = Real.cos (2*(2*Real.pi*x)) := by
      unfold wave mode
      have h : ((2*Real.pi*(2:ℤ):ℝ):ℂ)*Complex.I*(x:ℂ) =
          ((2*(2*Real.pi*x):ℝ):ℂ)*Complex.I := by push_cast; ring
      rw [h,Complex.exp_mul_I]
      rw [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub,
        Complex.cos_ofReal_re,Complex.sin_ofReal_im,neg_zero,add_zero]
    rw [he]
  have h : (∫ x in (0:ℝ)..1, (wave 2 x).re) = 0 := by
    have hc := Complex.reCLM.intervalIntegral_comp_comm ((wave_continuous 2).intervalIntegrable (μ:=volume) 0 1)
    rw [integral_wave] at hc
    norm_num at hc
    exact hc
  simp_rw [hcos]
  have hc : IntervalIntegrable (fun x => (wave 2 x).re/2) volume 0 1 :=
    ((Complex.continuous_re.comp (wave_continuous 2)).div_const _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hc]
  simp_rw [intervalIntegral.integral_div,h]
  norm_num

theorem harmonicDerivative_second_norm (j : ℤ) (z : ℝ) :
    ‖harmonicDerivative 2 j z‖ ≤ 1/2 := by
  unfold harmonicDerivative
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
    Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,sub_self,Real.exp_zero,wave_real,sq_abs]
  exact harmonic_square_integral

theorem harmonicDerivative_center_second {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.35) :
    (harmonicDerivative 2 0 z).re ≤ -0.46 := by
  let f := fun x : ℝ => ((harmonic x:ℂ)*Complex.I)^2*
    Complex.exp (((z*harmonic x:ℝ):ℂ)*Complex.I)*wave 0 x
  have hc : Continuous f :=
    ((((Complex.continuous_ofReal.comp harmonic_continuous).mul continuous_const).pow 2).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul harmonic_continuous)).mul continuous_const))).mul (wave_continuous _)
  have hForm (x : ℝ) : (f x).re = -harmonic x^2 * Real.cos (z*harmonic x) := by
    dsimp only [f]
    rw [wave_zero_mode,mul_one,mul_pow,show Complex.I^2 = -1 by exact Complex.I_sq,
      Complex.exp_mul_I]
    rw [← Complex.ofReal_pow]
    simp only [mul_neg,mul_one,neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.cos_ofReal_re,
      Complex.sin_ofReal_im,Complex.I_re,Complex.I_im,mul_zero,add_zero]
  change (∫ x in (0:ℝ)..1, f x).re ≤ _
  have hcoe := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ:=volume) 0 1)
  change (∫ x in (0:ℝ)..1, (f x).re) = (∫ x in (0:ℝ)..1, f x).re at hcoe
  rw [← hcoe]
  have he (x : ℝ) : (f x).re ≤ (-0.92:ℝ)*harmonic x^2 := by
    rw [hForm]
    have h := cos_quadratic (z*harmonic x)
    have hbx : |z*harmonic x| ≤ 0.35 := by
      rw [abs_mul,abs_of_nonneg hz]
      exact (mul_le_mul_of_nonneg_left (harmonic_abs_le x) hz).trans (by simpa using hz')
    have hs := pow_le_pow_left₀ (abs_nonneg _) hbx 2
    rw [sq_abs] at hs
    have hcos : 0.92 ≤ Real.cos (z*harmonic x) := by linarith only [h,hs]
    exact (mul_le_mul_of_nonpos_left hcos (neg_nonpos.mpr (sq_nonneg _))).trans_eq (by ring)
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((Complex.continuous_re.comp hc).intervalIntegrable _ _)
    (((harmonic_continuous.pow 2).const_mul (-0.92)).intervalIntegrable _ _) (fun x _ => he x)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul]
  change -0.92*(∫ x in (0:ℝ)..1, harmonic x^2) = _
  rw [harmonic_square_integral]
  norm_num

end KAM.III.Profile
