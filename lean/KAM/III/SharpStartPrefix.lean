import KAM.III.SharpStages
import KAM.III.HighPrefix

/-! Up to the extended initial cutoff the global type is paid at weight 100. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Slow
variable {p S x : ℝ}

theorem early_cross (hp : 1 ≤ p) (hs : 0 < S)
    (hS : S ≤ p^(0.98:ℝ)) (hx : p ≤ x) :
    x^(4:ℝ) ≤ p^2 * (1+x/S)^(100:ℝ) := by
  have hp' := zero_lt_one.trans_le hp
  have hx' := hp'.trans_le hx
  have hs8 : S^100 ≤ p^98 := by
    have hh := Real.rpow_le_rpow hs.le hS (by norm_num : (0:ℝ) ≤ 100)
    rw [← Real.rpow_mul hp'.le] at hh
    have he := hh.trans (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.98:ℝ)*100 ≤ 98))
    simpa only [show (100:ℝ) = ((100:ℕ):ℝ) by norm_num,show (98:ℝ) = ((98:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] using he
  have hh : S^100 ≤ p^2 * x^96 := by
    refine hs8.trans ?_
    rw [show (98:ℕ) = 2+96 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le hx _) (sq_nonneg _)
  have hxy : x/S ≤ 1+x/S := le_add_of_nonneg_left zero_le_one
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,show (100:ℝ) = ((100:ℕ):ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxy 100)
    (sq_nonneg p))
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ x^4 by positivity)).trans_eq (by ring)

theorem start_prefix (h : SparsePairs hw) (j : ℕ) (hs : 0 < S)
    (hS : S ≤ (h.P j:ℝ)^(0.98:ℝ)) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω S M 100 ∧ M^2 = spacingConstant * (h.P j:ℝ)^2 := by
  have hp : (1:ℝ) ≤ h.P j := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  refine prefix_of_point hw hs (by positivity) (by norm_num) ?_
  intro i hi
  by_cases he : i < h.P j
  · refine (High.before_den (k := h.index j+1) hw hi he).trans ?_
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow
      (le_add_of_nonneg_right (by positivity)) (by norm_num))
  · exact (global_point h i hi).trans (early_cross hp hs hS (Nat.cast_le.mpr (le_of_not_gt he)))

end KAM.III.Sharp
