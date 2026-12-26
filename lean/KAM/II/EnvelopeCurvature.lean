import KAM.II.EnvelopeOld

/-! Separate the last jump from all preceding frequencies. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω τ γ r s : ℝ} {N : ℕ} (w : Window ω N)

theorem jump_eq (r : ℝ) : w.jumpWeight r = (w.P:ℝ)^2 * w.u.W r := by
  rw [jumpWeight,sub_eq_add_neg,Real.rpow_add w.Ppos,Real.rpow_two,CF.Pair.W,mul_assoc]

theorem last_curvature (r : ℝ) :
    (w.P:ℝ)^2*K ω r w.P ≤ w.jumpWeight r := by
  rw [w.jump_eq]
  exact mul_le_mul_of_nonneg_left (w.u.K_le_W w.strict r) (sq_nonneg _)

theorem jump_last (r : ℝ) :
    w.jumpWeight r ≤ (2*Real.pi)^2*((w.P:ℝ)^2*K ω r w.P) := by
  rw [w.jump_eq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (w.u.W_le_K w.strict r) (sq_nonneg _)

theorem old_curvature (h : Assumptions ω τ γ r s) :
    w.curvature r ≤ max (w.jumpWeight r) (maxDivisor γ * (w.P:ℝ)^(oldExponent τ r)) := by
  apply w.curvature_le
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl|hp
  · apply le_max_of_le_left
    simpa only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] using
      (w.jumpWeight_pos r).le
  rcases hj.eq_or_lt with rfl|ht
  · exact le_max_of_le_left (w.last_curvature r)
  exact le_max_of_le_right (w.old_row h hp ht)

theorem regular_curvature (h : Assumptions ω τ γ r s) :
    w.curvature r ≤ (γ⁻¹)^2 * (w.P:ℝ)^(max 0 (2+2*τ-r)) := by
  apply w.curvature_le
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl|hp
  · simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hp
  rw [curvature_identity ω r hp]
  apply (mul_le_mul_of_nonneg_right (h.inv_sq hp) (by positivity)).trans
  rw [mul_assoc,← Real.rpow_add (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hj' (le_max_of_le_right (by linarith))).trans
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hj) (le_max_left _ _))) (sq_nonneg _)

end KAM.II.Window
