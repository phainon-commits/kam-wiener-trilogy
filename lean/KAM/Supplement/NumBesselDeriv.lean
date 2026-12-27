import KAM.Supplement.NumBessel

noncomputable section
namespace KAM.Supplement

open KAM.III.Profile KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

theorem modeHarmonic_pair (x : ℝ) :
    (harmonic x:ℂ) = (wave 1 x + wave (-1) x)/2 := by
  rw [← wave_conjugate]
  apply Complex.ext
  · simp [wave_one_re]
  · simp

theorem modeHarmonic_step (k : ℕ) (j : ℤ) (z : ℝ) :
    harmonicDerivative (k+1) j z =
      (Complex.I/2)*(harmonicDerivative k (j-1) z+harmonicDerivative k (j+1) z) := by
  let f : ℝ → ℂ := fun x => ((harmonic x:ℂ)*Complex.I)^k*
    Complex.exp (((z*harmonic x:ℝ):ℂ)*Complex.I)
  have hc : Continuous f :=
    (((Complex.continuous_ofReal.comp harmonic_continuous).mul continuous_const).pow k).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul harmonic_continuous)).mul continuous_const))
  have he (j' : ℤ) : harmonicDerivative k j' z = unitCoeff f j' := rfl
  have he' : harmonicDerivative (k+1) j z =
      unitCoeff (fun x => (Complex.I/2)*(f x*wave 1 x + f x*wave (-1) x)) j := by
    unfold harmonicDerivative unitCoeff
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [f]
    rw [pow_succ,modeHarmonic_pair]
    ring
  rw [he',varCoeff_scale,
    varCoeff_add (f:=fun x => f x*wave 1 x) (g:=fun x => f x*wave (-1) x)
      (hc.mul (wave_continuous 1)) (hc.mul (wave_continuous (-1))),
    varCoeff_wave,varCoeff_wave,he,he,sub_neg_eq_add]

theorem modeHarmonic_zero (j : ℤ) (z : ℝ) :
    harmonicDerivative 0 j z = Complex.I^j.natAbs*(besselJ j.natAbs z:ℂ) := by
  rw [harmonicDerivative_zero]
  by_cases hj : 0 ≤ j
  · have he : (j.natAbs:ℤ) = j := by omega
    exact he ▸ cosine_bessel_positive z j.natAbs
  · have he : -((j.natAbs:ℕ):ℤ) = j := by omega
    rw [← he,cosineExp_fourier_even]
    simpa only [Int.natAbs_neg,Int.natAbs_natCast] using cosine_bessel_positive z j.natAbs

theorem modeJ0'_complex (z : ℝ) : harmonicDerivative 1 0 z = -(besselJ 1 z:ℂ) := by
  rw [modeHarmonic_step 0 _ z,modeHarmonic_zero,modeHarmonic_zero]
  norm_num [Complex.I_sq]
  linear_combination (besselJ 1 z:ℂ)*Complex.I_sq

theorem modeJ1'_complex (z : ℝ) :
    harmonicDerivative 1 1 z = Complex.I*((besselJ 0 z:ℂ)-(besselJ 2 z:ℂ))/2 := by
  rw [modeHarmonic_step 0 _ z,modeHarmonic_zero,modeHarmonic_zero]
  norm_num [Complex.I_sq]
  ring

theorem modeJ0_hasDeriv (z : ℝ) : HasDerivAt (besselJ 0) (-besselJ 1 z) z := by
  have he : (fun x => (harmonicDerivative 0 0 x).re) = besselJ 0 := by
    funext x
    rw [modeHarmonic_zero]
    simp
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (harmonicDerivative_hasDeriv 0 0 z)
  change HasDerivAt (fun x => (harmonicDerivative 0 0 x).re) ((harmonicDerivative 1 0 z).re) z at h
  rw [he,modeJ0'_complex,Complex.neg_re,Complex.ofReal_re] at h
  exact h

theorem modeJ1_hasDeriv (z : ℝ) :
    HasDerivAt (besselJ 1) ((besselJ 0 z-besselJ 2 z)/2) z := by
  have he : (fun x => (harmonicDerivative 0 1 x).im) = besselJ 1 := by
    funext x
    rw [modeHarmonic_zero]
    norm_num [Complex.mul_im]
  have hd : (harmonicDerivative 1 1 z).im = (besselJ 0 z-besselJ 2 z)/2 := by
    rw [modeJ1'_complex]
    norm_num [Complex.mul_im,Complex.div_im,Complex.sub_re,Complex.sub_im]
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt z (harmonicDerivative_hasDeriv 0 1 z)
  change HasDerivAt (fun x => (harmonicDerivative 0 1 x).im) ((harmonicDerivative 1 1 z).im) z at h
  rwa [he,hd] at h

theorem modeJ0_second (z : ℝ) :
    (harmonicDerivative 2 0 z).re = (besselJ 2 z-besselJ 0 z)/2 := by
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (harmonicDerivative_hasDeriv 1 0 z))
  have H : HasDerivAt (fun y => (harmonicDerivative 1 0 y).re)
      ((harmonicDerivative 2 0 z).re) z := h
  simp_rw [modeJ0'_complex,Complex.neg_re,Complex.ofReal_re] at H
  have e := H.unique (modeJ1_hasDeriv z).neg
  rw [e]
  ring

theorem modeJ1_second (z : ℝ) :
    (conj Complex.I*harmonicDerivative 2 1 z).re = (besselJ 3 z-3*besselJ 1 z)/4 := by
  rw [modeHarmonic_step 1 1 z,show (1:ℤ)-1=0 by norm_num,modeJ0'_complex,
    show (1:ℤ)+1=2 by norm_num,modeHarmonic_step 0 2 z]
  rw [modeHarmonic_zero,modeHarmonic_zero]
  norm_num [pow_succ,Complex.I_sq,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.div_re,Complex.div_im]
  ring

end KAM.Supplement
