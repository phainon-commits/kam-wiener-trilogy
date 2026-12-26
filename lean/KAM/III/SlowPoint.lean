import KAM.III.SlowDen
import KAM.II.PrefixSum
import KAM.II.RenamePrefix

/-! Converting pointwise divisor estimates to a single shared prefix bound. -/
noncomputable section
namespace KAM.III.Slow
open KAM.I KAM.I.Strip KAM.II

variable {ω : ℝ} {hw : Irrational ω} {D b S : ℝ}

theorem prefix_of_point (hw : Irrational ω) (hS : 0 < S) (hD : 0 < D) (hb : 0 ≤ b)
    (h : ∀ i : ℕ, 0 < i → (chord ω i)⁻¹ ^ 2 ≤ D * (1+(i:ℝ)/S)^b) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M b ∧ M^2 = spacingConstant * D := by
  have hC := spacingConstant_pos
  have hc := mul_pos hC hD
  refine ⟨_,Real.sqrt_pos_of_pos hc,?_,Real.sq_sqrt hc.le⟩
  intro B _
  rw [Real.sq_sqrt hc.le,mul_assoc]
  refine prefix_sum hw (by positivity) ?_
  intro i hi hiB
  exact (h i hi).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hiB) hS.le) _) hb) hD.le)

theorem global_point (h : SparsePairs hw) (i : ℕ) (hi : 0 < i) :
    (chord ω i)⁻¹ ^ 2 ≤ (i:ℝ) ^ (4:ℝ) := by
  have hi' : (i:ℤ) ≠ 0 := by exact_mod_cast hi.ne'
  have hm := h.data.divisor i hi'
  change 1 ≤ chord ω i * |((i:ℤ):ℝ)|^(2:ℝ) at hm
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),Real.rpow_two,mul_comm] at hm
  have hh := (inv_le_iff_one_le_mul₀ (chord_pos hw hi')).mpr hm
  refine (pow_le_pow_left₀ (inv_nonneg.mpr (chord_pos hw hi').le) hh 2).trans_eq ?_
  rw [← pow_mul,← Real.rpow_natCast]
  norm_num

theorem half_scale (h : SparsePairs hw) (j : ℕ) :
    (h.U j:ℝ) ≤ (h.P j:ℝ)^(1/2:ℝ) ∧ (h.P j:ℝ)^(1/2:ℝ) ≤ 2*h.U j := by
  have hp := h.P_bounds j
  rw [← Real.sqrt_eq_rpow]
  constructor
  · exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hp.1)
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have hn : (h.P j:ℝ) ≤ 2*(h.U j:ℝ)^2 := by exact_mod_cast hp.2
    nlinarith [sq_nonneg (h.U j:ℝ)]

end KAM.III.Slow
