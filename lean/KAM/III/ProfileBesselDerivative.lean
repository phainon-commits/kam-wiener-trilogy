import KAM.III.ProfileBesselPositive
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Amplitude derivatives of the first-harmonic Fourier coefficients. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Filter Set
open scoped Topology ComplexConjugate

def harmonic (x : ℝ) : ℝ := Real.cos (2*Real.pi*x)

theorem harmonic_continuous : Continuous harmonic :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

theorem harmonic_abs_le (x : ℝ) : |harmonic x| ≤ 1 := Real.abs_cos_le_one _

theorem wave_one_re (x : ℝ) : (wave 1 x).re = harmonic x := by
  unfold wave mode harmonic
  have h : ((2*Real.pi*(1:ℤ):ℝ):ℂ)*Complex.I*(x:ℂ) =
      ((2*Real.pi*x:ℝ):ℂ)*Complex.I := by push_cast; norm_num; ring
  rw [h,Complex.exp_mul_I]
  rw [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub,
    Complex.cos_ofReal_re,Complex.sin_ofReal_im,neg_zero,add_zero]

theorem cosinePhase_val (z x : ℝ) : (cosinePhase z).val x = z*harmonic x := by
  unfold Phase.val
  change (eval (cosineSeq z) x).re = _
  rw [cosineSeq_split]
  have h₁ : Mem 0 (spike 1 ((z/2:ℝ):ℂ)) := summable_spike _ _ _
  have h₂ : Mem 0 (spike (-1) ((z/2:ℝ):ℂ)) := summable_spike _ _ _
  rw [h₁.eval_add h₂ (by simp),eval_spike,eval_spike,← wave_conjugate]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.conj_re,wave_one_re]
  ring

def harmonicDerivative (k : ℕ) (j : ℤ) (z : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..1, ((harmonic x:ℂ)*Complex.I)^k*
    Complex.exp (((z*harmonic x:ℝ):ℂ)*Complex.I)*wave (-j) x

theorem harmonicDerivative_zero (j : ℤ) (z : ℝ) :
    harmonicDerivative 0 j z = unitCoeff (phaseExp (cosinePhase z)) j := by
  simp only [harmonicDerivative,pow_zero,one_mul,unitCoeff,phaseExp,cosinePhase_val]

theorem harmonicDerivative_norm (k : ℕ) (j : ℤ) (z : ℝ) : ‖harmonicDerivative k j z‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (C:=(1:ℝ))
    (f:=fun x => ((harmonic x:ℂ)*Complex.I)^k*
      Complex.exp (((z*harmonic x:ℝ):ℂ)*Complex.I)*wave (-j) x) (fun x _ => by
        simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
          mul_one,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          Complex.I_re,Complex.I_im,mul_zero,sub_self,Real.exp_zero,wave_real]
        exact pow_le_one₀ (abs_nonneg _) (harmonic_abs_le x))
  simpa only [harmonicDerivative,sub_zero,abs_one,mul_one] using h

theorem harmonicDerivative_hasDeriv (k : ℕ) (j : ℤ) (z : ℝ) :
    HasDerivAt (harmonicDerivative k j) (harmonicDerivative (k+1) j z) z := by
  let A := fun k (z x : ℝ) => ((harmonic x:ℂ)*Complex.I)^k*
    Complex.exp (((z*harmonic x:ℝ):ℂ)*Complex.I)*wave (-j) x
  have hC (k : ℕ) (y : ℝ) : Continuous (A k y) :=
    (((Complex.continuous_ofReal.comp harmonic_continuous).mul continuous_const).pow k).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul harmonic_continuous)).mul continuous_const)) |>.mul (wave_continuous _)
  have hd (x y : ℝ) : HasDerivAt (fun t => A k t x) (A (k+1) y x) y := by
    have h := (((((hasDerivAt_id y).mul_const (harmonic x)).ofReal_comp).mul_const Complex.I).cexp
      |>.const_mul (((harmonic x:ℂ)*Complex.I)^k)).mul_const (wave (-j) x)
    have he : A (k+1) y x = ((harmonic x:ℂ)*Complex.I)^k *
        (Complex.exp (((y*harmonic x:ℝ):ℂ)*Complex.I)*((harmonic x:ℂ)*Complex.I))*wave (-j) x := by
      dsimp only [A]
      rw [pow_succ]
      ring
    rw [he]
    simpa only [A,id_eq,one_mul] using h
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=A k) (F':=A (k+1)) (bound:=fun _ : ℝ => 1) (s:=Set.univ)
    Filter.univ_mem (Eventually.of_forall (fun y => (hC _ y).aestronglyMeasurable))
    ((hC _ z).intervalIntegrable _ _) (hC _ z).aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2
  · exact ae_of_all _ fun x _ y _ => by
      unfold A
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
        mul_one,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,sub_self,Real.exp_zero,wave_real]
      exact pow_le_one₀ (abs_nonneg _) (harmonic_abs_le x)
  · exact ae_of_all _ fun x _ y _ => hd x y

end KAM.III.Profile
