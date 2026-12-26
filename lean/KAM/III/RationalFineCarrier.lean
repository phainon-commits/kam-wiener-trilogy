import KAM.III.RationalFineUniqueActual
import KAM.III.RationalFineLocalActual

noncomputable section
namespace KAM.III
open KAM.I.Strip Finset

theorem rational_fine_carrier_lower {P U L ν : ℕ} {ell w : ℝ} (s : Cells.Scale P U L ell w)
    (hP : 1 < (P:ℝ)) (hν : 0 < ν) (g : ℤ×ℤ) :
    (P:ℝ)^(rationalPlanLedger P w ell g ν).loExp ≤ ‖mode 1‖*((L:ℝ)*(ν:ℝ)/U^2) := by
  let p := (P:ℝ)
  let k := rationalPlanLedger p w ell g ν
  let μ := rationalLagExp p ν
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr s.mesh
  have hU₂ : (U:ℝ)^2 ≤ p := by
    have H := pow_le_pow_left₀ hU.le s.mesh_hi 2
    rw [show (0.5:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow,Real.sq_sqrt hp.le] at H
    exact H
  have hνEq := rationalLagExp_eq hP hν
  have hsize : (L:ℝ)*(ν:ℝ)/p = p^(ell+μ-1) := by
    rw [s.size,hνEq,← Real.rpow_add hp]
    have H := Real.rpow_sub hp (ell+μ) 1
    rw [Real.rpow_one] at H
    exact H.symm
  have hAlpha : 0.51457 ≤ alpha-1 := by norm_num [alpha]
  have hExp : k.loExp ≤ ell+μ-1 := by
    have H := le_max_right (0:ℝ) (alpha-ell)
    change (51457+100000*(μ-max 0 (alpha-ell)))/100000 ≤ ell+μ-1
    linarith only [H,hAlpha]
  have hνpos : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν
  have hPi : 1 ≤ ‖mode 1‖ := by rw [norm_mode]; norm_num; linarith [Real.pi_gt_three]
  calc
    p^k.loExp ≤ p^(ell+μ-1) := pow_order hP.le hExp
    _ = (L:ℝ)*(ν:ℝ)/p := hsize.symm
    _ ≤ (L:ℝ)*(ν:ℝ)/U^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hU₂
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hPi

end KAM.III
