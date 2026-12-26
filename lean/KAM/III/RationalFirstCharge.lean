import KAM.III.RationalPlanCharge
import KAM.III.RationalPlanGeometry

noncomputable section
namespace KAM.III
open Finset

theorem rational_plan_first_charge {ι : Type*} {P U ν : ℕ}
    {C w μ A B E β ζ Λ : ℝ}
    (T : Finset ι) (I : ι → Cells.Arc U) (cls : ℤ → Fin 8) (c : Fin 8)
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < U)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hArc : (T.card:ℝ) ≤ A*(P:ℝ)^(0.00193:ℝ))
    (hNear : ((Cells.nearby P U ν C w).card:ℝ) ≤ (6*C+1)*(P:ℝ)^(rationalA+0.0484+μ-w))
    (hΛ : (P:ℝ)^(0.505-b₀+μ) ≤ Λ)
    (hcases : (β=0.19 ∧ ζ=0.216) ∨ (β=0.27 ∧ ζ=0.011))
    (f : (ι×ℕ) → ℤ → ℤ → ℝ)
    (h : ∀ b ∈ Cells.layout P U T, ∀ j ∈ Cells.nearby P U ν C w,
      ∀ n ∈ Cells.pairs ((Cells.plan P I cls c) b).members ν,
      f b j n ≤ ((B*(P:ℝ)^((0.059+β)/5)+E*(P:ℝ)^ζ)/((P:ℝ)^(-β)*Λ))/(U:ℝ)) :
    (∑ b ∈ Cells.layout P U T, ∑ j ∈ Cells.nearby P U ν C w,
      ∑ n ∈ Cells.pairs ((Cells.plan P I cls c) b).members ν, f b j n) ≤
      (6*C+1)*A*(B+E)*(P:ℝ)^(-w-0.034) := by
  let H := (B*(P:ℝ)^((0.059+β)/5)+E*(P:ℝ)^ζ)/((P:ℝ)^(-β)*Λ)
  have hΛ₀ : 0 < Λ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hP) _).trans_le hΛ
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine (rational_plan_sum_charge T I cls c hU hH f h).trans ?_
  have hprod := mul_le_mul hArc hNear (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right hprod hH).trans ?_
  rw [mul_comm (A*(P:ℝ)^(0.00193:ℝ))]
  exact (rational_taylor_insert_budget hP (show 0 ≤ 6*C+1 by positivity) hA hB hE hΛ rfl).trans
    (mul_le_mul_of_nonneg_left
      (pow_order hP (rational_preliminary_exponents rationalA_range.2 hcases)) (by positivity))

end KAM.III
