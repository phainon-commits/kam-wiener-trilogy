import KAM.III.ProfileQuadraticBand

/-! The quadratic profile value, with uniform cubic remainder. -/
noncomputable section
namespace KAM.III.Profile

def bend : ℝ := W/4-(w (-1)+w 3)/8

def quadraticValue (z : ℝ) : ℝ := W+initialSlope*z-bend*z^2

theorem quadraticShape_wsum (z : ℝ) :
    (∑' j, w j*quadraticShape z (j-1)) = quadraticValue z := by
  have hfin : ∀ j ∉ ({-1,0,1,2,3}:Finset ℤ), w j*quadraticShape z (j-1) = 0 := by
    intro j hj
    have he : j ≠ -1 ∧ j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 := by
      simpa [not_or] using hj
    simp [quadraticShape,show j-1 ≠ 0 by omega,show j-1 ≠ 1 by omega,
      show j-1 ≠ -1 by omega,show j-1 ≠ 2 by omega,show j-1 ≠ -2 by omega]
  rw [tsum_eq_sum hfin]
  norm_num [quadraticShape,quadraticValue,bend,initialSlope,W]
  ring

theorem quadraticValue_error {p : Phase} (hp : FirstHarmonic p) (hz : p.cost ≤ 1) :
    |B 1 p-quadraticValue p.cost| ≤ mass*p.cost^3/4 := by
  let z := p.cost
  let f := fun j : ℤ => w j*‖unitCoeff (phaseExp p) (j-1)‖
  let g := fun j : ℤ => w j*quadraticShape z (j-1)
  have hf : Summable f := by
    apply weight_summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _))
    intro j
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (coeff_bound (f:=phaseExp p) (fun x => (phaseExp_norm p x).le) (j-1)) (weight_nonneg j)
  have hg : Summable g := by
    apply summable_of_ne_finset_zero (s:=({-1,0,1,2,3}:Finset ℤ))
    intro j hj
    have he : j ≠ -1 ∧ j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 := by
      simpa [not_or] using hj
    simp only [g,quadraticShape,if_neg (show j-1 ≠ 0 by omega),
      if_neg (show ¬(j-1=1 ∨ j-1= -1) by omega),
      if_neg (show ¬(j-1=2 ∨ j-1= -2) by omega),mul_zero]
  have he (j : ℤ) : |f j-g j| ≤ w j*(z^3/4) := by
    dsimp [f,g]
    rw [← mul_sub,abs_mul,abs_of_nonneg (weight_nonneg j),← first_quadratic_norm hp hz]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg j)
    exact (abs_norm_sub_norm_le _ _).trans (quadraticApprox_coeff p le_rfl hz (j-1))
  have hd := (weight_summable.mul_right (z^3/4)).of_nonneg_of_le (fun j => abs_nonneg _) he
  change |(∑' j, f j)-quadraticValue z| ≤ _
  rw [← quadraticShape_wsum z,← Summable.tsum_sub hf hg]
  calc
    _ ≤ ∑' j, |f j-g j| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (show Summable (fun j => ‖f j-g j‖) by simpa only [Real.norm_eq_abs] using hd)
    _ ≤ ∑' j, w j*(z^3/4) := hd.tsum_le_tsum he (weight_summable.mul_right (z^3/4))
    _ = _ := by rw [tsum_mul_right]; unfold mass; ring
end KAM.III.Profile

