import KAM.III.ProfileQuadraticOpt

/-! Uniform error in the penalized one-harmonic approximation. -/
noncomputable section
namespace KAM.III.Profile

def onsetError (U : ℝ) := initialSlope*U + onsetRate*initialSlope*U^2 +
  (onsetRate* |bend|+mass/4)*U^3

theorem onset_error_nonneg {U : ℝ} (hU : 0 ≤ U) : 0 ≤ onsetError U := by
  have := onsetRate_pos
  have := initialSlope_pos
  have := mass_nonneg
  unfold onsetError
  positivity

theorem objective_quadratic_error {ε U : ℝ} (he : 0 ≤ ε)
    {p : Phase} (hp : FirstHarmonic p)
    (hz : p.cost ≤ 1) (hscale : p.cost ≤ U*ε)
    (hpen : onsetRate*p.cost/(1+ε) ≤ 1) :
    |objective (onset*(1+ε)) 1 p-
        (W+initialSlope*ε*p.cost-onsetCurvature*p.cost^2)| ≤ onsetError U*ε^3 := by
  let z := p.cost
  let x := ε/(1+ε)
  let k := onsetRate
  have hk : 0 < k := onsetRate_pos
  have hpos : 0 < 1+ε := by linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ ε := (div_le_iff₀ hpos).2 (by nlinarith)
  have hx₁ : x ≤ 1 := (div_le_one₀ hpos).2 (by linarith)
  have hxc : 1-x = (1+ε)⁻¹ := by unfold x; field_simp; ring
  have hxe : ε*x = ε-x := by unfold x; field_simp; ring
  have hz₀ : 0 ≤ z := p.cost_nonneg
  have hz₂ : z^2 ≤ (U*ε)^2 := pow_le_pow_left₀ hz₀ hscale 2
  have hz₃ : z^3 ≤ (U*ε)^3 := pow_le_pow_left₀ hz₀ hscale 3
  have hp' : 2*Real.pi*p.cost/(onset*(1+ε)) = k*z/(1+ε) := by
    rw [← div_mul_eq_mul_div,onset_rate_identity he]
    dsimp [k,z]
    ring
  have hfirst : |objective (onset*(1+ε)) 1 p-
      (1-k*z/(1+ε))*quadraticValue z| ≤ mass*z^3/4 := by
    rw [objective,penalty,hp',max_eq_left (sub_nonneg.mpr hpen),← mul_sub,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hpen)]
    have h := mul_le_mul_of_nonneg_right
      (sub_le_self 1 (by positivity : 0 ≤ k*z/(1+ε))) (abs_nonneg (B 1 p-quadraticValue z))
    exact (h.trans_eq (one_mul _)).trans (quadraticValue_error hp hz)
  have hδ : (1-k*z/(1+ε))*quadraticValue z-
      (W+initialSlope*ε*z-onsetCurvature*z^2) =
        -initialSlope*ε*x*z+k*initialSlope*x*z^2+k*bend*(1-x)*z^3 := by
    have hdiv : k*z/(1+ε) = k*z*(1-x) := by rw [hxc,div_eq_mul_inv]
    rw [hdiv,quadraticValue,onsetCurvature_eq]
    change (1-k*z*(1-x))*(W+initialSlope*z-bend*z^2)-
      (W+initialSlope*ε*z-(bend+k*initialSlope)*z^2) = _
    have hka : k*W = initialSlope := onsetRate_mul_peak
    linear_combination (x-1)*z*hka + initialSlope*z*hxe
  have ha := initialSlope_pos.le
  have hb₁ : |(-initialSlope*ε*x*z)| ≤ initialSlope*U*ε^3 := by
    rw [show -initialSlope*ε*x*z = -(initialSlope*ε*x*z) by ring,abs_neg,
      abs_of_nonneg (by positivity)]
    have h := mul_le_mul hx' hscale hz₀ he
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ initialSlope*ε by positivity)
    nlinarith only [h']
  have hb₂ : |k*initialSlope*x*z^2| ≤ k*initialSlope*U^2*ε^3 := by
    rw [abs_of_nonneg (by positivity)]
    have h := mul_le_mul hx' hz₂ (sq_nonneg _) he
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ k*initialSlope by positivity)
    nlinarith only [h']
  have hb₃ : |k*bend*(1-x)*z^3| ≤ k* |bend| *U^3*ε^3 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hk.le,abs_of_nonneg (sub_nonneg.mpr hx₁),
      abs_of_nonneg (by positivity : 0 ≤ z^3)]
    have h := mul_le_mul (sub_le_self 1 hx) hz₃ (show 0 ≤ z^3 by positivity) zero_le_one
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ k* |bend| by positivity)
    nlinarith only [h']
  have hb₄ : mass*z^3/4 ≤ (mass/4)*U^3*ε^3 := by
    have h' := mul_le_mul_of_nonneg_left hz₃ mass_nonneg
    nlinarith only [h']
  have hh := abs_sub_le (objective (onset*(1+ε)) 1 p)
    ((1-k*z/(1+ε))*quadraticValue z) (W+initialSlope*ε*z-onsetCurvature*z^2)
  rw [hδ] at hh
  have ht := abs_add_le (-initialSlope*ε*x*z+k*initialSlope*x*z^2) (k*bend*(1-x)*z^3)
  have ht' := abs_add_le (-initialSlope*ε*x*z) (k*initialSlope*x*z^2)
  unfold onsetError
  change |objective (onset*(1+ε)) 1 p-(W+initialSlope*ε*z-onsetCurvature*z^2)| ≤ _
  dsimp [k] at hb₂ hb₃
  nlinarith only [hh,ht,ht',hfirst,hb₁,hb₂,hb₃,hb₄]

end KAM.III.Profile



