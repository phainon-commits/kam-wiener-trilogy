import KAM.III.SlowTailPoint

/-! Uniform bounds through the long gap for shells in the tail of the slow input. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω p x V S t C : ℝ} {hw : Irrational ω} {f : X} {j K L : ℕ}

theorem tail_cross (hp : 1 ≤ p) (hu : p^(1/2:ℝ) ≤ 2*V)
    (hs : 1 ≤ S) (hS : S ≤ p^(0.49999:ℝ)) (hx : V ≤ x) :
    x^(4:ℝ) ≤ gapCost fixedGap * (ceiling p S)^2 * (1+x/S)^(fixedGap+4) := by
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
  have hn := ceiling_pos hp' S
  have hg' : S^(2:ℝ) ≤ gapCost fixedGap*y^fixedGap := by
    have he := Real.rpow_le_rpow (Real.rpow_nonneg hp'.le _) hg gap_ge
    rw [← Real.rpow_mul hp'.le,Real.mul_rpow (by norm_num) hy'.le] at he
    refine (Real.rpow_le_rpow hs'.le hS (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← Real.rpow_mul hp'.le]
    refine ((Real.rpow_le_rpow_of_exponent_le hp (by linarith [gap_long])).trans he).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity)
  calc
    x^(4:ℝ) ≤ (S*y)^(4:ℝ) := Real.rpow_le_rpow hx'.le hxy (by norm_num)
    _ = S^(2:ℝ) * S^2 * y^(4:ℝ) := by
      rw [Real.mul_rpow hs'.le hy'.le,Real.rpow_two,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      ring
    _ ≤ (gapCost fixedGap*y^fixedGap) * (ceiling p S)^2 * y^(4:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hg'
        (pow_le_pow_left₀ hs'.le (le_max_right _ _) 2)
        (sq_nonneg _) (mul_nonneg (gapCost_pos gap_ge).le (by positivity))) (by positivity)
    _ = _ := by
      change _ = gapCost fixedGap * (ceiling p S)^2 * y^(fixedGap+4)
      rw [Real.rpow_add hy']
      ring

theorem tail_prefix (h : SparsePairs hw) (j : ℕ)
    (hs : 1 ≤ S) (hS : S ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M (fixedGap+4) ∧
      M^2 = spacingConstant * (gapCost fixedGap * (ceiling (h.P (j+1)) S)^2) := by
  let p : ℝ := h.P (j+1)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hv := ceiling_pos (zero_lt_one.trans_le hp) S
  have hg := gapCost_pos gap_ge
  apply prefix_of_point hw (zero_lt_one.trans_le hs) (by positivity) (by linarith [gap_sum])
  intro i hi
  by_cases hu : i < h.U (j+1)
  · exact past_scale hp hs (Nat.cast_nonneg _) (inv_nonneg.mpr
      (chord_pos hw (by exact_mod_cast hi.ne' : (i:ℤ) ≠ 0)).le) (earlier_inv h j i hi hu)
  · exact (global_point h i hi).trans (tail_cross hp (half_scale h (j+1)).2 hs hS
      (Nat.cast_le.mpr (le_of_not_gt hu)))

end KAM.III.Slow
