import KAM.II.CurvatureRow

/-! The two useful estimates for the same prefix profile below P. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω τ γ r s : ℝ} {N i j B : ℕ} (w : Window ω N)

def secondBudget (r x : ℝ) :=
  min (w.curvature r * x^(r-2)) ((w.P:ℝ)^2*x^(r-3))

theorem secondBudget_pos (hw : Irrational ω) (r : ℝ) (hj : 0 < j) :
    0 < w.secondBudget r j := by
  have := w.curvature_pos hw r
  have := w.Ppos
  unfold secondBudget
  positivity

theorem chord_moment (h : Assumptions ω τ γ r s) (hi : 0 < i) (hp : i ≤ w.P) :
    ((chord ω i)⁻¹)^2 ≤ (γ⁻¹)^2*(w.P:ℝ)^2 * (i:ℝ)^(r-3) := by
  have hu := w.chord_curvature r hi hp
  apply (hu.trans (mul_le_mul_of_nonneg_right (w.curvature_upper h) (by positivity))).trans
  have hi' : 0 < (i:ℝ) := by positivity
  rw [show r-2 = 1+(r-3) by ring,Real.rpow_add hi',Real.rpow_one,← mul_assoc,
    sq (w.P:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (by positivity)) (by positivity)

theorem second_row (h : Assumptions ω τ γ r s)
    (hj : 0 < j) (hi : 0 < i) (hp : i ≤ w.P) (hb : i ≤ B) :
    ((chord ω i)⁻¹)^2 ≤ maxDivisor γ * w.secondBudget r j * (1+(B:ℝ)/j)^r := by
  have hu := w.curvature_pos h.irr r
  have ht : 0 ≤ r-3 := by linarith [h.regular,h.tau]
  have hc := maxDivisor_pos γ
  have hj' : 0 < (j:ℝ) := by positivity
  unfold secondBudget
  rcases le_total (w.curvature r * (j:ℝ)^(r-2)) ((w.P:ℝ)^2 * (j:ℝ)^(r-3)) with h₁|h₁
  · rw [min_eq_left h₁,mul_assoc]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (maxDivisor_ge γ))
    rw [mul_assoc]
    exact (w.chord_curvature r hi hp).trans (mul_le_mul_of_nonneg_left
      (profile_power hj' (by linarith) (by linarith) hb) hu.le)
  rw [min_eq_right h₁,← mul_assoc,mul_assoc (maxDivisor γ * (w.P:ℝ)^2)]
  exact (w.chord_moment h hi hp).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    (profile_power hj' ht (by linarith) hb) (by positivity) (by positivity))

end KAM.II.Window
