import KAM.III.SlowGap
import KAM.III.SlowBand

/-! The four slow estimates at a common positive strip. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II
open Wiener (X proj)

variable {ω : ℝ} {hw : Irrational ω} {C S d δ : ℝ}

def fixedGap : ℝ := 159996
theorem gap_ge : 0 ≤ fixedGap := by norm_num [fixedGap]
theorem gap_long : 0.49999*3 ≤ 0.00001*fixedGap := by norm_num [fixedGap]
theorem gap_sum : 4 ≤ fixedGap + 4 := le_add_of_nonneg_left gap_ge

theorem slow_prefix (h : SparsePairs hw) (j : ℕ)
    (hs : 1 ≤ S) (hS : S ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hd : budget d δ) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M (fixedGap+4) ∧
      M^2 * S^(d-r) ≤ spacingConstant * gapCost fixedGap * (h.P (j+1):ℝ)^δ := by
  let p : ℝ := h.P (j+1)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hs' := zero_lt_one.trans_le hs
  have hg := gapCost_pos gap_ge
  have hc (i : ℕ) (hi : 0 < i) : (chord ω i)⁻¹ ^ 2 ≤
      gapCost fixedGap * p^δ * S^(r-d) * (1+(i:ℝ)/S)^((fixedGap+4):ℝ) := by
    by_cases hu : i < h.U (j+1)
    · have hr : 0 ≤ r-d := by unfold r; linarith [hd.2.1]
      have hy : (1:ℝ) ≤ 1+(i:ℝ)/S := le_add_of_nonneg_right (by positivity)
      have he : (i:ℝ) ≤ S*(1+(i:ℝ)/S) := by
        have hh : S*((i:ℝ)/S) = i := by field_simp
        rw [mul_add,mul_one,hh]
        exact le_add_of_nonneg_left hs'.le
      refine (past_small h j i hi hu hd).trans ?_
      rw [mul_assoc (gapCost fixedGap*p^δ)]
      apply mul_le_mul (mul_le_mul_of_nonneg_right (gapCost_ge gap_ge) (by positivity)) ?_
        (by positivity) (by positivity)
      refine (Real.rpow_le_rpow (by positivity) he hr).trans ?_
      rw [Real.mul_rpow hs'.le (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy
        (by unfold r; linarith [hd.1,gap_long])) (by positivity)
    · exact (global_point h i hi).trans (slow_cross gap_ge gap_long hp (half_scale h (j+1)).2 hs hS
        (Nat.cast_le.mpr (le_of_not_gt hu)) hd)
  obtain ⟨M,hM,hm,he⟩ := prefix_of_point hw hs' (by positivity) (by linarith [gap_sum]) hc
  refine ⟨M,hM,hm,le_of_eq ?_⟩
  rw [he,← mul_assoc,← mul_assoc,mul_assoc _ (S^(r-d)),← Real.rpow_add hs',sub_add_sub_cancel,
    sub_self,Real.rpow_zero,mul_one]

def constant (d : ℕ) : ℝ := 512^d * cost (fixedGap+4) * (spacingConstant * gapCost fixedGap)

theorem constant_pos (d : ℕ) : 0 < constant d := by
  have hc := spacingConstant_pos
  have hg := gapCost_pos gap_ge
  have h₁ := prefixSingleFactor_pos (show 0 ≤ fixedGap+4 by linarith [gap_sum]) (by norm_num : (0:ℝ) < 1/128)
  unfold constant cost
  positivity

theorem slow_moment (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) {N : ℕ}
    (hN : (N:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ))
    {m : ℕ} (hd : budget m δ) :
    Mem (width N) (jet m (axis ω r 0 (proj N f))) ∧
    size (width N) (jet m (axis ω r 0 (proj N f))) ≤
      constant m * (h.P (j+1):ℝ)^δ * ‖f‖ := by
  have hm : m ≤ 7 := by
    have he : (m:ℝ) ≤ 7 := by linarith [hd.2.1]
    exact_mod_cast he
  have h₁ (i : ℕ) (hi : 0 < i) (hi' : i ≤ N) :=
    slow_prefix h j (Nat.one_le_cast.mpr hi) ((Nat.cast_le.mpr hi').trans hN) hd
  obtain ⟨hu,hv⟩ := prefix_moment h.data reg le_rfl hf hm (by linarith [gap_sum]) h₁
  refine ⟨hu,hv.trans ?_⟩
  rw [← mul_assoc (512^m*cost (fixedGap+4))]
  exact mul_le_mul_of_nonneg_left (Wiener.proj_norm _ _)
    (mul_nonneg (constant_pos m).le (by positivity))

end KAM.III.Slow
