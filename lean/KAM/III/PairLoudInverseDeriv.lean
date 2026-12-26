import KAM.III.PairLoudImplicit

noncomputable section
namespace KAM.III.History.Loud

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def inverseShift (ν : E) (s : E → ℝ) (x : E) : E := x+s x • ν

theorem inverseShift_deriv (ν : E) {s : E → ℝ} {x : E}
    (hs : DifferentiableAt ℝ s x) :
    HasFDerivAt (inverseShift ν s)
      (ContinuousLinearMap.id ℝ E + (fderiv ℝ s x).smulRight ν) x := by
  simpa only [inverseShift,Pi.add_def,id_eq] using!
    (hasFDerivAt_id x).add (hs.hasFDerivAt.smul_const ν)

theorem inverse_derivative_formula (ν : E) {v s : E → ℝ} {x : E}
    (hv : DifferentiableAt ℝ v (inverseShift ν s x)) (hs : DifferentiableAt ℝ s x)
    (hEq : ∀ y, s y = -v (inverseShift ν s y))
    (hn : 1+fderiv ℝ v (inverseShift ν s x) ν ≠ 0) :
    fderiv ℝ s x =
      (-(1+fderiv ℝ v (inverseShift ν s x) ν)⁻¹) • fderiv ℝ v (inverseShift ν s x) := by
  let A := fderiv ℝ v (inverseShift ν s x)
  let S := fderiv ℝ s x
  have hF := (hv.hasFDerivAt.comp x (inverseShift_deriv ν hs)).neg
  have h : HasFDerivAt s (-(A ∘L (ContinuousLinearMap.id ℝ E + S.smulRight ν))) x := by
    simpa only [Function.comp_def,Pi.neg_def,← hEq] using hF
  apply ContinuousLinearMap.ext
  intro z
  have h₁ := congrArg (· z) h.fderiv
  change S z=(-(A ∘L (ContinuousLinearMap.id ℝ E + S.smulRight ν))) z at h₁
  simp only [ContinuousLinearMap.comp_apply,neg_apply,add_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul,smul_eq_mul] at h₁
  change S z = -(1+A ν)⁻¹*A z
  have H : (1+A ν)*S z = -(A z) := by linarith only [h₁]
  field_simp [show (1+A ν)≠0 from hn]
  linarith only [H]

theorem inverse_derivative_bound (ν : E) {v s : E → ℝ} {x : E} {B : ℝ}
    (hv : DifferentiableAt ℝ v (inverseShift ν s x)) (hs : DifferentiableAt ℝ s x)
    (hEq : ∀ y, s y = -v (inverseShift ν s y))
    (hB : ‖fderiv ℝ v (inverseShift ν s x)‖ ≤ B)
    (hsmall : |fderiv ℝ v (inverseShift ν s x) ν| ≤ 1/2) :
    ‖fderiv ℝ s x‖ ≤ 2*B := by
  let A := fderiv ℝ v (inverseShift ν s x)
  have hden : (1/2:ℝ) ≤ 1+A ν := by linarith only [(abs_le.mp hsmall).1]
  have hp : 0 < 1+A ν := lt_of_lt_of_le (by norm_num) hden
  rw [inverse_derivative_formula ν hv hs hEq hp.ne',norm_smul,norm_neg,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)]
  have hh : (1+A ν)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [hden]
  exact mul_le_mul hh hB (norm_nonneg _) (by norm_num)

end

end KAM.III.History.Loud
