import KAM.III.RationalCutoffTaylorIBP

noncomputable section
namespace KAM.III

theorem rational_cutoff_nested {χ : ℝ → ℝ} (hOne : ∀ t, |t| ≤ 1 → χ t=1)
    (hZero : ∀ t, 2 ≤ |t| → χ t=0) {η₀ η₁ t : ℝ}
    (h₀ : 0 < η₀) (h₁ : 0 < η₁) (hη : 2*η₁ ≤ η₀) :
    χ (t/η₀)*χ (t/η₁)=χ (t/η₁) := by
  by_cases h : 2 ≤ |t/η₁|
  · simp [hZero _ h]
  · have H : |t| < 2*η₁ := by
      have h' := lt_of_not_ge h
      rwa [abs_div,abs_of_pos h₁,div_lt_iff₀ h₁] at h'
    have H' : |t/η₀| ≤ 1 := by
      rw [abs_div,abs_of_pos h₀,div_le_one h₀]
      exact H.le.trans hη
    rw [hOne _ H',one_mul]

theorem rational_cutoff_difference_times {χ : ℝ → ℝ} (hOne : ∀ t, |t| ≤ 1 → χ t=1)
    (η₀ η₁ t : ℝ) :
    (rationalReciprocal χ η₁ t-rationalReciprocal χ η₀ t)*t=χ (t/η₀)-χ (t/η₁) := by
  rw [sub_mul,rationalReciprocal_times hOne,rationalReciprocal_times hOne]
  ring

theorem rational_cutoff_difference_zero {χ : ℝ → ℝ} (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    {η₀ η₁ t : ℝ} (h₀ : 0 < η₀) (h₁ : 0 < η₁) (hη : η₁ ≤ η₀)
    (ht : 2*η₀ ≤ |t|) :
    χ (t/η₀)-χ (t/η₁)=0 := by
  have H (η : ℝ) (hpos : 0 < η) (h : η ≤ η₀) : 2 ≤ |t/η| := by
    rw [abs_div,abs_of_pos hpos,le_div_iff₀ hpos]
    linarith
  rw [hZero _ (H η₀ h₀ le_rfl),hZero _ (H η₁ h₁ hη),sub_self]

end KAM.III
