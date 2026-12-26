import KAM.II.LagMean

noncomputable section
namespace KAM.II
open I I.Strip I.Newton MeasureTheory

theorem mode_neg_lag (j : ℤ) : mode (-j) = -mode j := by
  simp only [mode,Int.cast_neg,mul_neg,neg_mul,Complex.ofReal_neg]

theorem wave_deriv_lag (j : ℤ) (z : ℂ) :
    HasDerivAt (wave j) (mode j*wave j z) z := by
  simpa only [Coeff.diagonal_apply,mul_one,one_mul] using
    deriv_term (fun _ => 1) j z

theorem wave_period_lag (j : ℤ) (z : ℂ) : wave j (z+1)=wave j z := by
  simpa only [eval_spike,one_mul] using eval_periodic (spike j 1) z

theorem axis_wave_pullback_deriv {ρ : ℝ} {w : Strip.Seq} (hw : Mem ρ w) (hρ : 0 < ρ)
    (j : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => wave (-j) ((y : ℂ)-eval w y))
      (-mode j*wave (-j) ((x : ℂ)-eval w x)*(1-eval (D w) x)) x := by
  have ha := ((hasDerivAt_id' (x:ℂ)).comp_ofReal).sub (axis_deriv hw hρ x)
  change HasDerivAt ((wave (-j)) ∘ fun y : ℝ => (y : ℂ)-eval w y) _ x
  have h : (1-eval (D w) x)*(mode (-j)*wave (-j) ((x : ℂ)-eval w x)) =
      -mode j*wave (-j) ((x : ℂ)-eval w x)*(1-eval (D w) x) := by
    rw [mode_neg_lag]
    ring
  rw [← h]
  exact (wave_deriv_lag (-j) ((x : ℂ)-eval w x)).scomp x ha
/-- Exact nonzero Fourier row of the inverse-composition update.
The linear weight is on the original lift derivative. -/
theorem candidate_nonzero_integral {ρ R : ℝ} {u w v : Strip.Seq}
    (hρ : 0 < ρ) (hR : ρ ≤ R) (hu : Mem R u) (hdu : Mem R (D u))
    (hw : Mem R w) (hd : Mem R (D w))
    (hsmall : size R w<ρ) (hslope : size R (D w)<1)
    (hv : Mem ρ v) (hvsmall : size ρ v<R-ρ) (hfix : compose w v=v)
    (j : ℤ) (hj : j ≠ 0) :
    mode j * candidate u v j =
      ∫ x in (0:ℝ)..1, eval (slope u) x * wave (-j) ((x : ℂ)-eval w x) := by
  have hR0 : 0 ≤ R := hρ.le.trans hR
  have hRp : 0 < R := hρ.trans_le hR
  let a : ℝ → ℂ := fun x => eval u x+eval w x
  let da : ℝ → ℂ := fun x => eval (D u) x+eval (D w) x
  let W : ℝ → ℂ := fun x => wave (-j) ((x : ℂ)-eval w x)
  let b : ℝ → ℂ := fun x => 1-eval (D w) x
  let dW : ℝ → ℂ := fun x => -mode j*W x*b x
  have hda (x : ℝ) : HasDerivAt a (da x) x := (axis_deriv hu hRp x).add (axis_deriv hw hRp x)
  have hdW (x : ℝ) : HasDerivAt W (dW x) x := axis_wave_pullback_deriv hw hRp j x
  have hWc : Continuous W := continuous_iff_continuousAt.mpr (fun x => (hdW x).continuousAt)
  have hdc : Continuous da := (hdu.continuous_eval hR0).add (hd.continuous_eval hR0)
  have hbc : Continuous b := continuous_const.sub (hd.continuous_eval hR0)
  have hWdc : Continuous dW := (continuous_const.mul hWc).mul hbc
  have hpW : W 1=W 0 := by
    change wave (-j) ((1:ℂ)-eval w 1)=wave (-j) ((0:ℂ)-eval w 0)
    rw [axis_eval_period,show (1:ℂ)-eval w 0 = (0-eval w 0)+1 by ring,wave_period_lag]
  have hpa : a 1=a 0 := by change eval u 1+eval w 1=eval u 0+eval w 0; rw [axis_eval_period,axis_eval_period]
  have hparts := integral_periodic_parts a da W dW hda hdW hdc hWdc hpa hpW
  have hmul :
      (∫ x in (0:ℝ)..1, a x*dW x) =
        -mode j*(∫ x in (0:ℝ)..1, a x*W x*b x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change a x*(-mode j*W x*b x) = _
    ring
  rw [hmul] at hparts
  rw [candidate_fourier_pullback hρ hR hu hw hd hsmall hslope hv hvsmall hfix]
  change mode j*(∫ x in (0:ℝ)..1, a x*W x*b x) = _
  have hzero : (∫ x in (0:ℝ)..1, W x*b x)=0 := by
    have h := strip_pullback_displacement (mem_spike ρ (-j) (1:ℂ)) hw hd hRp hsmall
    have hj' : (0 : ℤ) ≠ -j := by omega
    simpa only [W,b,eval_spike,one_mul,spike,if_neg hj'] using h
  have he : (fun x : ℝ => eval (slope u) x*W x) =
      fun x => da x*W x+W x*b x := by
    funext x
    rw [eval_slope hdu (by simpa using hR0)]
    dsimp only [da,b]
    ring
  simp_rw [show wave (-j) ((_:ℂ)-eval w _) = W _ from rfl]
  have hI : IntervalIntegrable (fun x => da x*W x) volume 0 1 := (hdc.mul hWc).intervalIntegrable _ _
  have hJ : IntervalIntegrable (fun x => W x*b x) volume 0 1 := (hWc.mul hbc).intervalIntegrable _ _
  rw [he,intervalIntegral.integral_add hI hJ,hzero,add_zero]
  linear_combination -hparts
end KAM.II
