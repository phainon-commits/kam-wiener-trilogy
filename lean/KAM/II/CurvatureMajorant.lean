import KAM.II.CurvatureBudget
import KAM.II.RenamePrefix

/-! A single prefix majorant paying for the second and third moments. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω τ γ r s : ℝ} {N L i j B : ℕ} (w : Window ω N)

def curvatureCost (_τ γ _r _s : ℝ) :=
  spacingConstant * (jumpFactor * maxDivisor γ)

theorem curvatureCost_pos (τ γ r s : ℝ) : 0 < curvatureCost τ γ r s :=
  mul_pos spacingConstant_pos (mul_pos jumpFactor_pos (maxDivisor_pos γ))

theorem second_prefix (h : Assumptions ω τ γ r s) (hr : w.InRange (r-s) L)
    (hj : 0 < j) (hj' : j ≤ N) (B : ℕ) :
    (∑ k ∈ Wiener.indices B, ((chord ω k)⁻¹)^2) ≤
      curvatureCost τ γ r s * w.secondBudget r j * (1+(B:ℝ)/j)^(r-s+r) := by
  have hu := w.secondBudget_pos h.irr r hj
  have hc := maxDivisor_pos γ
  have hp := jumpFactor_pos
  rw [curvatureCost,mul_assoc spacingConstant,mul_assoc spacingConstant]
  apply prefix_sum h.irr (by positivity)
  intro i hi hb
  have hv := w.second_row h hj (lt_min hi w.u.hq) (min_le_right _ _) ((min_le_left _ _).trans hb)
  apply (hr.prefix h hj hj' hi hb).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hp.le)
    (by positivity : 0 ≤ (1+(B:ℝ)/j)^(r-s))).trans_eq
  rw [Real.rpow_add (by positivity)]
  ring

theorem curvatureMajorant (h : Assumptions ω τ γ r s) (hr : w.InRange (r-s) L)
    (hj : 0 < j) (hj' : j ≤ N) :
    ∃ M : ℝ, 0 < M ∧ PrefixMajorant ω j M (r-s+r) ∧
      M^2*(j:ℝ)^(2-r) ≤ curvatureCost τ γ r s * w.curvature r ∧
      M^2*(j:ℝ)^(3-r) ≤ curvatureCost τ γ r s * (w.P:ℝ)^2 := by
  have hc := curvatureCost_pos τ γ r s
  have hd := mul_pos hc (w.secondBudget_pos h.irr r hj)
  refine ⟨Real.sqrt _,Real.sqrt_pos_of_pos hd,?_,?_,?_⟩
  · intro B _
    rw [Real.sq_sqrt hd.le]
    exact w.second_prefix h hr hj hj' B
  · rw [Real.sq_sqrt hd.le,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [show 2-r = -(r-2) by ring,Real.rpow_neg (by positivity),← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    exact min_le_left _ _
  · rw [Real.sq_sqrt hd.le,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [show 3-r = -(r-3) by ring,Real.rpow_neg (by positivity),← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    exact min_le_right _ _

end KAM.II.Window
