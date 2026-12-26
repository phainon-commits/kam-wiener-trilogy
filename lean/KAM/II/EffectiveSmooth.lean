import KAM.II.EffectiveTaylor

/-! Force derivatives on the band used to compare a correction to its true target. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip Newton
open Wiener (X proj)

variable {W : ℕ} {F : Strip.Seq} {B : ℝ}

theorem smooth_force (hW : 1 ≤ (W:ℝ)) (hF : Force F) (hb : size (2/W) F ≤ B) :
    Smooth (1/W) ((2*W:ℝ)^2*B) F := by
  have hp := zero_lt_one.trans_le hW
  have h0 := (size_nonneg _ _).trans hb
  have hσ : 0 < 1/(2*W:ℝ) := by positivity
  have h₁ := (hF.1 (2/W)).derivative hσ
  have h₂ := h₁.1.derivative hσ
  rw [show 2/(W:ℝ)-1/(2*W)-1/(2*W) = 1/W by ring,one_div (2*W:ℝ),inv_inv] at h₂
  rw [show 2/(W:ℝ)-1/(2*W) = 3/(2*W) by ring,one_div (2*W:ℝ),inv_inv] at h₁
  refine ⟨by positivity,?_,?_⟩
  · intro z hz
    have hz' : |z.im| ≤ 3/(2*W:ℝ) := by
      apply le_trans (show |z.im| ≤ 1/W from hz)
      field_simp
      norm_num
    refine (h₁.1.eval_bound hz').trans (h₁.2.trans ?_)
    exact mul_le_mul (by nlinarith) hb (size_nonneg _ _) (by positivity)
  · intro z hz
    have h₂' : size (1/W) (D (D F)) ≤ (2*W:ℝ) * size (3/(2*W)) (D F) := by
      simpa only [show 2/(W:ℝ)-(2*W:ℝ)⁻¹ = 3/(2*W) by ring] using h₂.2
    rw [sq,mul_assoc]
    exact (h₂.1.eval_bound hz).trans (h₂'.trans
      (mul_le_mul_of_nonneg_left (h₁.2.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
        (by positivity)))

end KAM.II.Effective
