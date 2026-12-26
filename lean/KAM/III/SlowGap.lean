import KAM.III.SlowPoint

/-! Large prefixes reach across the gap between the slow scale and U. -/
noncomputable section
namespace KAM.III.Slow

def gapCost (e : ℝ) : ℝ := 16 * (2:ℝ) ^ e
variable {p u x S d δ e : ℝ}
theorem gapCost_ge (he : 0 ≤ e) : 16 ≤ gapCost e := by
  unfold gapCost
  exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (by norm_num) he)
theorem gapCost_pos (he : 0 ≤ e) : 0 < gapCost e := lt_of_lt_of_le (by norm_num) (gapCost_ge he)

theorem slow_cross (he₀ : 0 ≤ e) (he₁ : 0.49999*3 ≤ 0.00001*e) (hp : 1 ≤ p) (hu : p^(1/2:ℝ) ≤ 2*u)
    (hs : 1 ≤ S) (hS : S ≤ p^(0.49999:ℝ))
    (hx : u ≤ x) (hd : budget d δ) :
    x^(4:ℝ) ≤ gapCost e * p^δ * S^(r-d) * (1+x/S)^(e+4) := by
  let y := 1+x/S
  have hp' := zero_lt_one.trans_le hp
  have hs' := zero_lt_one.trans_le hs
  have hx' : 0 < x := by linarith [Real.rpow_pos_of_pos hp' (1/2:ℝ)]
  have hy : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have hy' := zero_lt_one.trans_le hy
  have hg : p^(0.00001:ℝ) ≤ 2*y := by
    have he := mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hp'.le (0.00001:ℝ))
    rw [← Real.rpow_add hp',show (0.00001:ℝ)+0.49999=1/2 by norm_num] at he
    have hf := (le_div_iff₀ hs').mpr (show p^(0.00001:ℝ)*S ≤ 2*x by linarith)
    unfold y
    rw [mul_div_assoc] at hf
    linarith
  have hxy : x ≤ S*y := by
    unfold y
    have hxe : S*(x/S) = x := by field_simp
    rw [mul_add,mul_one,hxe]
    exact le_add_of_nonneg_left hs'.le
  have hg' : S^(4-(r-d)) ≤ (2:ℝ)^e*y^e := by
    have he := Real.rpow_le_rpow (Real.rpow_nonneg hp'.le _) hg he₀
    rw [← Real.rpow_mul hp'.le,Real.mul_rpow (by norm_num) hy'.le] at he
    refine (Real.rpow_le_rpow_of_exponent_le hs (show 4-(r-d) ≤ (3:ℝ) by unfold r; linarith [hd.2.1])).trans ?_
    refine (Real.rpow_le_rpow hs'.le hS (by norm_num : (0:ℝ) ≤ 3)).trans ?_
    rw [← Real.rpow_mul hp'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hp he₁).trans he
  have hc : (2:ℝ)^e ≤ gapCost e * p^δ := by
    refine le_trans ?_ (le_mul_of_one_le_right (gapCost_pos he₀).le (Real.one_le_rpow hp hd.2.2.1))
    unfold gapCost
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  calc
    x^(4:ℝ) ≤ (S*y)^(4:ℝ) := Real.rpow_le_rpow hx'.le hxy (by norm_num)
    _ = S^(4-(r-d)) * S^(r-d) * y^(4:ℝ) := by
      rw [Real.mul_rpow hs'.le hy'.le,← Real.rpow_add hs',sub_add_cancel]
    _ ≤ (gapCost e*p^δ*y^e) * S^(r-d) * y^(4:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hg'.trans (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity)) (by positivity)
    _ = _ := by
      change _ = gapCost e * p^δ * S^(r-d) * y^(e+4)
      rw [Real.rpow_add hy']
      ring

end KAM.III.Slow
