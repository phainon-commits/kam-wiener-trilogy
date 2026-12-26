import KAM.I.FitBall

/-! The cutoff comparison with the physical multiplier. -/
namespace KAM.I.Fit
open Strip (K K_kernel chord_nat chord_pos wave wave_real)
variable {ω A c t : ℝ} {l N : ℕ}

theorem K_multiple (hω : Irrational ω) (A : ℝ) (hl : 0 < l) {q : ℕ} (hq : 0 < q) :
    K ω A q ≤ ((l:ℝ)^(-A)/(l:ℝ)^2)⁻¹ * K ω A (l*q) := by
  rw [K_kernel,le_inv_mul_iff₀ (by positivity)]
  apply Coeff.kernelWeight_multiple _ (wave_real ω 1) _ _ _ hl
  rw [← chord_nat]
  exact chord_pos hω (by exact_mod_cast (Nat.mul_pos hl hq).ne')

theorem fixed_multiple (hc : 0 < c) :
    ∃ l : ℕ, 0 < l ∧ ∀ t : ℝ, ∀ N : ℕ, c < t*size (N+1) → 1 ≤ t * ↑(l*size N) := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2/c)
  have hl' : 0 < l := Nat.cast_pos.mp (lt_trans (by positivity : (0:ℝ) < 2/c) hl)
  refine ⟨l,hl',?_⟩
  intro t N h
  rw [size_step] at h
  rw [Nat.cast_mul]
  have hh := (div_lt_iff₀ hc).mp hl
  linarith [mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr hl' : (0:ℝ) < l)]

end KAM.I.Fit
