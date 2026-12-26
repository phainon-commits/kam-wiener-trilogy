import KAM.II.FixedLaw
import KAM.II.EnvelopeCurvature

/-! Equivalent high-regularity tests. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)

def smoothTest (hw : Irrational ω) (A : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ n,
    Q hw n ^ 2 / (P hw n ^ (2*A+2) * star hw A n) ≤ B

theorem smooth_identity (hb : BddAbove (Set.range (K ω A))) (ha : 0 ≤ A) (n : ℕ) :
    (cross hw A n / P hw n ^ 2)^(A+2) =
      Q hw n ^ 2 / (P hw n ^ (2*A+2) * star hw A n) := by
  have hp := Ppos hw n
  have hs := star_pos hw hb n
  rw [Real.div_rpow (cross_pos hw hb n).le (by positivity),cross_pow hw hb ha,mul_pow,
    ← Real.rpow_two (P hw n),← Real.rpow_mul hp.le,
    show 2*(A+2)=2+(2*A+2) by ring,Real.rpow_add hp,Real.rpow_two]
  field_simp

theorem smooth_iff (a : Assumptions ω τ γ r s) (hr : 2*τ+2 ≤ r) :
    test hw (r-s) r ↔ smoothTest hw (r-s) := by
  have ha : 0 ≤ r-s := by linarith [a.weight]
  have hu : 0 < r-s+2 := by linarith
  constructor
  · rintro ⟨B,hB,h⟩
    refine ⟨B^(r-s+2),by positivity,fun n => ?_⟩
    have hx := cross_pos hw a.bdd n
    rw [← smooth_identity hw a.bdd ha]
    apply Real.rpow_le_rpow (by positivity) _ hu.le
    exact (div_le_iff₀ (pow_pos (Ppos hw n) _)).mpr
      ((le_mul_of_one_le_right hx.le (Tge hw r n)).trans (h n))
  rintro ⟨B,hB,h⟩
  have hg := growth_pos γ
  refine ⟨B^((r-s+2)⁻¹)*growth γ,by positivity,fun n => ?_⟩
  have hx := cross_pos hw a.bdd n
  have ht : cross hw (r-s) n / P hw n ^ 2 ≤ B^((r-s+2)⁻¹) := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hu,
      Real.rpow_inv_rpow hB.le hu.ne',smooth_identity hw a.bdd ha]
    exact h n
  rw [mul_right_comm (B^_)]
  exact mul_le_mul ((div_le_iff₀ (pow_pos (Ppos hw n) _)).mp ht)
    ((T_le_cap hw r n).trans (cap_smooth hw a hr n)) (zero_le_one.trans (Tge _ _ _))
    (by positivity)

theorem smooth_control (a : Assumptions ω τ γ r s) (hr : 2*τ+2 ≤ r)
    (h : test hw (r-s) r) : controlled hw (r-s) r := by
  obtain ⟨B,hB,hv⟩ := h
  have hg := a.pos
  refine ⟨B*(γ⁻¹)^2,by positivity,?_⟩
  intro N n w _
  have hb := w.regular_curvature a
  rw [max_eq_left (by linarith : 2+2*τ-r ≤ 0),Real.rpow_zero,mul_one] at hb
  rw [mul_right_comm B]
  exact mul_le_mul ((le_mul_of_one_le_right (cross_pos hw a.bdd n).le
    (Tge hw r n)).trans (hv n)) hb (w.curvature_pos hw r).le (by positivity)

end Fixed
end KAM.II
