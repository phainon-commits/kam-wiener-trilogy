import KAM.II.FixedInterpolate
import KAM.II.FixedSmooth
import KAM.II.FixedCap

/-! Passing from the current denominator to the largest earlier
denominator, with no subsequence or limiting exceptions. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {ω τ γ r s A : ℝ} {N i j n : ℕ}

namespace Fixed
variable (hw : Irrational ω)

variable {B : ℝ}

theorem cheap_cross (a : Assumptions ω τ γ r s)
    (hx : cross hw (r-s) n ≤ P hw n) :
    cross hw (r-s) n * cap hw r n ≤ growth γ * P hw n ^ 2 :=
  (mul_le_mul hx (cap_growth hw a n) (zero_le_one.trans (cap_ge hw r n))
    (Ppos hw n).le).trans_eq (by ring)

theorem narrow_control (a : Assumptions ω τ γ r s)
    (hr : 9/2 < r) (hr' : r < 41/8) (hs : s < 1) (hB : 1 ≤ B)
    (ht : ∀ j, cross hw (r-s) j * T hw r j ≤ B*P hw j ^ 2) (n : ℕ) :
    cross hw (r-s) n * cap hw r n ≤
      max (growth γ) (max B (crossingCost (r-s) B)) * P hw n ^ 2 := by
  rcases le_total (cross hw (r-s) n) (P hw n) with hx|hx
  · exact (cheap_cross hw a hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  obtain ⟨i,hi,he⟩ := cap_attained hw r n
  rcases hi.eq_or_lt with rfl|hi
  · rw [he]
    exact ((mul_le_mul_of_nonneg_left (D_le_T hw r _)
      (cross_pos hw a.bdd _).le).trans (ht _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  exact (safe_cross hw a (zero_lt_one.trans_le hB) (safe_improved hr hr' a.out)
    (D_le_cap hw r le_rfl) (improved_cap hw a hr hs hB ht hx hi he)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem old_control (a : Assumptions ω τ γ r s)
    (hs : Safe (r-s) r (oldExponent τ r)) (h : test hw (r-s) r) :
    controlled hw (r-s) r := by
  obtain ⟨B,hB,ht⟩ := h
  refine ⟨max B (crossingCost (r-s) (maxDivisor γ)),hB.trans_le (le_max_left _ _),?_⟩
  intro N n w he
  have hu := w.old_curvature a
  unfold Window.jumpWeight Window.P Window.Q at hu
  rw [he] at hu
  change w.curvature r ≤ max (D hw r n) (maxDivisor γ * P hw n ^ (oldExponent τ r)) at hu
  rcases le_or_gt (w.curvature r) (D hw r n) with hl|hl
  · exact ((mul_le_mul_of_nonneg_left (hl.trans (D_le_T hw r n))
      (cross_pos hw a.bdd n).le).trans (ht n)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hv := (le_max_iff.mp hu).resolve_left hl.not_ge
  exact (safe_cross hw a (maxDivisor_pos γ) hs hl.le hv).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem control (a : Assumptions ω τ γ r s) (hr : τ ≤ 2 ∨ 2*τ+2 ≤ r)
    (h : test hw (r-s) r) : controlled hw (r-s) r := by
  by_cases hs : 2*τ+2 ≤ r
  · exact smooth_control hw a hs h
  by_cases hh : Safe (r-s) r (oldExponent τ r)
  · exact old_control hw a hh h
  obtain ⟨h₁,h₂,h₃⟩ := thin a (hr.resolve_right hs) (lt_of_not_ge hs) hh
  obtain ⟨B,_,ht⟩ := h
  have ht' (j) := (ht j).trans
    (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) B) (sq_nonneg _))
  refine ⟨max (growth γ) (max (max 1 B) (crossingCost (r-s) (max 1 B))),
    (growth_pos γ).trans_le (le_max_left _ _),?_⟩
  intro N n w he
  exact (mul_le_mul_of_nonneg_left (compare_cap a w hw n he).1
    (cross_pos hw a.bdd n).le).trans (narrow_control hw a h₁ h₂ h₃ (le_max_left _ _) ht' n)

theorem criterion (a : Assumptions ω τ γ r s) (hr : τ ≤ 2 ∨ 2*τ+2 ≤ r)
    {F : ℕ → ℝ → ℝ} (h : Sandwich ω (r-s) r F) :
    LinearLaw ω (r-s) F ↔ test hw (r-s) r :=
  ⟨necessary_law hw a h,fun hh => sufficient_law hw a h (control hw a hr hh)⟩

end Fixed
end KAM.II
