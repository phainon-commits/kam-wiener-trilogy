import KAM.III.RationalPolynomialIntegral

noncomputable section
namespace KAM.III
open Set Polynomial MeasureTheory intervalIntegral

theorem rationalReciprocal_taylor_bound {χ χ' D D' : ℝ → ℝ} (T : ℝ[X])
    {a b η K E : ℝ} (hab : a ≤ b) (hη : 0 < η) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t)
    (hχB : ∀ t, |χ t| ≤ 1) (hχD : ∀ t, |χ' t| ≤ K)
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    (hV : ∀ x ∈ Icc a b, |D x-T.eval x| ≤ η)
    (hD : ∀ x ∈ Icc a b, |D' x-T.derivative.eval x| ≤ E)
    (hS : (b-a)*E ≤ η)
    (hR : IntervalIntegrable (fun x => |rationalReciprocalDerivative χ χ' η (D x)*D' x|)
      volume a b) :
    (∫ x in a..b, |rationalReciprocalDerivative χ χ' η (D x)*D' x|) ≤
      (10*K+10)*(3*(T.natDegree+1)*Real.pi+1)/η := by
  let F := fun x => |T.derivative.eval x| /(η^2+(T.eval x)^2)
  have hF : Continuous F := T.derivative.continuous.abs.div
    (continuous_const.add (T.continuous.pow 2)) (fun x => by positivity)
  have hC : 0 ≤ 10*K+10 := by linarith
  have hPoint (x : ℝ) (hx : x ∈ Icc a b) :
      |rationalReciprocalDerivative χ χ' η (D x)*D' x| ≤
        (10*K+10)*(3*F x+E/η^2) := by
    have hDX : |D' x| ≤ |T.derivative.eval x|+E := by
      have H := abs_add_le (D' x-T.derivative.eval x) (T.derivative.eval x)
      rw [sub_add_cancel] at H
      linarith [hD x hx]
    have hQ : η^2+(T.eval x)^2 ≤ 3*(η^2+(D x)^2) := by
      have H := pow_le_pow_left₀ (abs_nonneg _) (hV x hx) 2
      rw [sq_abs] at H
      nlinarith only [H,sq_nonneg (2*D x-T.eval x),sq_nonneg (D x)]
    have hDen : 0 < η^2+(D x)^2 := by positivity
    have hDenT : 0 < η^2+(T.eval x)^2 := by positivity
    rw [abs_mul]
    calc
      _ ≤ ((10*K+10)/(η^2+(D x)^2))*(|T.derivative.eval x|+E) :=
        mul_le_mul (rationalReciprocal_derivative_bound hη hK hχ hχB hχD hOne hZero (D x))
          hDX (abs_nonneg _) (div_nonneg hC hDen.le)
      _ = (10*K+10)*(|T.derivative.eval x| /(η^2+(D x)^2)+E/(η^2+(D x)^2)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply add_le_add
        · change |T.derivative.eval x| /(η^2+(D x)^2) ≤
            3*(|T.derivative.eval x| /(η^2+(T.eval x)^2))
          have H := mul_le_mul_of_nonneg_left hQ (abs_nonneg (T.derivative.eval x))
          field_simp [hDen.ne',hDenT.ne']
          nlinarith only [H]
        · exact div_le_div_of_nonneg_left hE (by positivity) (by nlinarith)
  have hI := intervalIntegral.integral_mono_on hab hR
    ((continuous_const.mul ((hF.const_mul 3).add continuous_const)).intervalIntegrable a b) hPoint
  refine hI.trans ?_
  change (∫ x in a..b, (10*K+10)*(3*F x+E/η^2)) ≤ _
  rw [mul_div_assoc]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((hF.const_mul 3).intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  have hP := rational_polynomial_arctan_integral T hη hab
  have hSmall : (b-a)*(E/η^2) ≤ 1/η := by
    have hs := div_le_div_of_nonneg_right hS (sq_nonneg η)
    calc
      _ = ((b-a)*E)/η^2 := by ring
      _ ≤ η/η^2 := hs
      _ = _ := by field_simp
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    _ ≤ 3*((T.natDegree+1)*Real.pi/η)+1/η :=
      add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num)) hSmall
    _ = (3*(T.natDegree+1)*Real.pi+1)/η := by ring

end KAM.III
