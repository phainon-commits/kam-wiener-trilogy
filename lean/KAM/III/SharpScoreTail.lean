import KAM.III.SharpFocused
import KAM.III.ProfileTransitionFourierMass
import KAM.III.SharpStages

/-! Quadratic summability on the omitted part of the labelled progression. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

theorem weight_quadratic (k : ℤ) (hk : k ≠ 0) : w k ≤ 16/(k:ℝ)^2 := by
  have hk₀ : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hk₁ : 1 ≤ |(k:ℝ)| := by
    have hh := abs_pos.mpr hk
    have hh' : 1 ≤ |k| := by omega
    exact_mod_cast hh'
  have hb : |(k:ℝ)| ≤ 4*|(k:ℝ)-golden| := by
    have ha := abs_add_le ((k:ℝ)-golden) golden
    rw [sub_add_cancel,abs_of_pos (show 0 < golden by linarith [golden_bounds.1])] at ha
    linarith only [hk₁,ha,golden_bounds.2]
  have hh : 0 < |(k:ℝ)-golden| := by linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [mul_pow,sq_abs,sq_abs] at hs
  rw [w,← one_div,div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hh)) (sq_pos_of_ne_zero hk₀)]
  linarith only [hs]

theorem weight_outside (hp : 0 < P) (s : Finset ℤ) :
    ∑ k ∈ s, (if depth P < k.natAbs then w k else 0) ≤ 64*error P := by
  let v (k : ℤ) := if depth P < k.natAbs then w k else 0
  have hn (k : ℤ) : 0 ≤ v k := by unfold v; split <;> first | exact weight_nonneg _ | exact le_rfl
  have hs : Summable v := weight_summable.of_nonneg_of_le hn (fun k => by
    unfold v
    split
    · exact le_rfl
    · exact weight_nonneg _)
  have hh := quadratic_fourier_tail w weight_nonneg (by norm_num : (0:ℝ) ≤ 16)
    weight_quadratic (depth_pos hp)
  apply ((hs.sum_le_tsum s (fun k _ => hn k)).trans hh).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (save hp
    (by norm_num [c₀] : (-0.001:ℝ) ≤ -c₀)) (by norm_num))
  rw [Real.rpow_neg (Nat.cast_nonneg _),← div_eq_mul_inv]
  have := depth_pos hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [(depth_bounds hp).1]

def shortRows (P : ℕ) : Finset ℤ := Finset.Icc (-(depth P:ℤ)) (depth P:ℤ)

theorem extend_score (hp : 0 < P) (hF : Energy F) (Q : ℕ) (s : Finset ℤ) :
    ∑ k ∈ s, w k*‖F ((Q:ℤ)+k*(P:ℤ))‖ ≤
      (∑ k ∈ shortRows P, w k*‖F ((Q:ℤ)+k*(P:ℤ))‖)+64*error P := by
  let v (k : ℤ) := w k*‖F ((Q:ℤ)+k*(P:ℤ))‖
  have hv (k : ℤ) : 0 ≤ v k := mul_nonneg (weight_nonneg _) (norm_nonneg _)
  have hs : ∑ k ∈ s ∩ shortRows P, v k ≤ ∑ k ∈ shortRows P, v k :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun k _ _ => hv k)
  refine le_trans ?_ (add_le_add hs (weight_outside hp s))
  rw [← Finset.filter_mem_eq_inter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k ∈ shortRows P
  · rw [if_pos hk]
    exact le_add_of_nonneg_right (by split <;> first | exact weight_nonneg _ | exact le_rfl)
  · have hb : depth P < k.natAbs := by
      rw [shortRows,Finset.mem_Icc] at hk
      omega
    rw [if_neg hk,if_pos hb,zero_add]
    exact mul_le_of_le_one_right (weight_nonneg k) (hF.row _)

end KAM.III.Sharp
