import KAM.III.LedgerSignedScale
import KAM.III.PairLoudTuned
import KAM.III.PairLoudPowers

noncomputable section
namespace KAM.III.History.Loud

/-- Raise the block comparability bounds to any nonnegative real power. -/
theorem regrade_power {u v e a b β : ℝ} (hu : 0 < u) (ha : 0 < a) (hb : 0 < b)
    (hl : a*u^e ≤ v) (hh : v ≤ b*u^e) (hβ : 0 ≤ β) :
    a^β*u^(e*β) ≤ v^β ∧ v^β ≤ b^β*u^(e*β) := by
  have hae : 0 ≤ a*u^e := by positivity
  have hl' := Real.rpow_le_rpow hae hl hβ
  have hh' := Real.rpow_le_rpow (hae.trans hl) hh hβ
  rw [Real.mul_rpow ha.le (Real.rpow_nonneg hu.le _),← Real.rpow_mul hu.le] at hl'
  rw [Real.mul_rpow hb.le (Real.rpow_nonneg hu.le _),← Real.rpow_mul hu.le] at hh'
  exact ⟨hl',hh'⟩

theorem Block.loud_m_bounds (b : History.Block) (hq : b.loud=true) :
    let U : ℝ := b.U.curr
    let m : ℝ := (coeff b.slow).curr
    ((6:ℝ)^(-mu))*U^mu ≤ m ∧ m ≤ 2*(2:ℝ)^mu*U^mu := by
  dsimp
  let U : ℝ := b.U.curr
  have hU : 0 < U := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hv := b.loud_D_scale hq
  have hh : (6:ℝ)^(-dExponent)*U^dExponent ≤ b.D.curr := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤6),mul_comm,← div_eq_mul_inv]
    exact hv.1
  have hpre : 0 ≤ wordExponent := by norm_num [wordExponent,mu,dExponent]
  have H := regrade_power hU (pow_pos_of_large (by norm_num : (1:ℝ)≤6) _)
    (pow_pos_of_large (by norm_num : (1:ℝ)≤2) _) hh hv.2 hpre
  obtain ⟨_,_,_,_,hm,hm',_,_⟩ := b.loud_scale hq
  have eq₀ : dExponent*wordExponent=mu := by norm_num [dExponent,wordExponent,mu]
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤6),← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    show -dExponent*wordExponent = -mu by linarith only [eq₀],eq₀] at H
  exact ⟨H.1.trans hm,hm'.trans ((mul_le_mul_of_nonneg_left H.2 (by norm_num)).trans_eq (by ring))⟩

theorem Block.loud_E_scale (b : History.Block) (hq : b.loud=true) :
    let U : ℝ := b.U.curr
    ((6:ℝ)^(-e)/2)*U^e ≤ b.E.curr ∧ (b.E.curr:ℝ) ≤ 2*(2:ℝ)^e*U^e := by
  dsimp
  let U : ℝ := b.U.curr
  have hU : 0 < U := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hv := b.loud_D_scale hq
  have hh : (6:ℝ)^(-dExponent)*U^dExponent ≤ b.D.curr := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤6),mul_comm,← div_eq_mul_inv]
    exact hv.1
  have hpre : 0 ≤ preExponent := by norm_num [preExponent,mu,dExponent]
  have H := regrade_power hU (pow_pos_of_large (by norm_num : (1:ℝ)≤6) _)
    (pow_pos_of_large (by norm_num : (1:ℝ)≤2) _) hh hv.2 hpre
  have he : dExponent*preExponent=e := by norm_num [dExponent,preExponent,mu,e]
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤6),← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    show -dExponent*preExponent = -e by linarith only [he],he] at H
  refine ⟨?_,b.E_bounds.2.trans ((mul_le_mul_of_nonneg_left H.2 (by norm_num)).trans_eq (by ring))⟩
  calc
    _ = ((6:ℝ)^(-e)*U^e)/2 := by ring
    _ ≤ ((b.D.curr:ℝ)^preExponent)/2 := div_le_div_of_nonneg_right H.1 (by norm_num)
    _ ≤ _ := b.E_bounds.1

end KAM.III.History.Loud
