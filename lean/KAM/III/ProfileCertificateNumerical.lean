import KAM.III.ProfileCertificateChecks
import KAM.III.ProfileCertificateChecksMiddle
import KAM.III.ProfileCertificateChecksLast
import KAM.III.ProfileCertificateFactor

/-! The exact rational matrix certificate. -/
noncomputable section
namespace KAM.III.Profile.Certificate

theorem every_row_valid (i : ℕ) (hi : i < 30) : rowValid i = true := by
  rcases (show i < 10 ∨ 10 ≤ i ∧ i < 20 ∨ 20 ≤ i by omega) with h|⟨h₀,h₁⟩|h
  · exact List.all_eq_true.mp rows_valid_zero i (List.mem_range.mpr h)
  · have hh := List.all_eq_true.mp rows_valid_ten (i-10) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le h₀] at hh
  · have hh := List.all_eq_true.mp rows_valid_twenty (i-20) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le h] at hh

theorem rational_form_nonneg (x : ℕ → ℝ) :
    0 ≤ quadratic 30 (fun i j => (form i j:ℝ)) x :=
  form_positive_of_factor every_row_valid pivots_valid x

theorem rational_pivot_bound (i : ℕ) (hi : i < 30) :
    (pivotFloor:ℝ) < (pivot i:ℝ)/((grid:ℝ)*(precedingPivot i:ℝ)) :=
  (pivotValid_sound (pivots_valid i hi)).2

end KAM.III.Profile.Certificate
