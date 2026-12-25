import KAM.I.StripWeight
import KAM.I.CoeffFourier

/-! Loss of strip width for real polynomial weights and differentiation. -/
noncomputable section
namespace KAM.I.Strip

def rate (a σ : ℝ) : ℝ := a ^ a / σ ^ a

theorem power_exp {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    x ^ a ≤ a ^ a * Real.exp x := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa using Real.one_le_exp hx
  have he : x / a ≤ Real.exp (x/a) := by linarith [Real.add_one_le_exp (x/a)]
  have ht := Real.rpow_le_rpow (div_nonneg hx ha) he ha
  rw [Real.div_rpow hx ha, ← Real.exp_mul, div_mul_cancel₀ _ h.ne'] at ht
  exact (div_le_iff₀' (Real.rpow_pos_of_pos h a)).mp ht

theorem power_loss {a σ : ℝ} (ha : 0 ≤ a) (hs : 0 < σ) (k : ℤ) :
    |(k:ℝ)| ^ a ≤ rate a σ * weight σ k := by
  have he : σ * |(k:ℝ)| ≤ 2 * Real.pi * σ * |(k:ℝ)| :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hs.le (by linarith [Real.two_le_pi]))
      (abs_nonneg _)
  have ht := (power_exp ha (mul_nonneg hs.le (abs_nonneg (k:ℝ)))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Real.rpow_nonneg ha _))
  rw [Real.mul_rpow hs.le (abs_nonneg _)] at ht
  unfold rate weight
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' (Real.rpow_pos_of_pos hs a)).mpr ht

theorem Mem.multiplier {f m : Seq} {ρ σ C : ℝ} (hf : Mem ρ f)
    (h : ∀ k, ‖m k‖ ≤ C * weight σ k) :
    Mem (ρ-σ) (Coeff.diagonal m f) ∧
    size (ρ-σ) (Coeff.diagonal m f) ≤ C * size ρ f := by
  apply hf.diagonal (m := m)
  intro k
  calc
    _ ≤ weight (ρ-σ) k * (C * weight σ k) :=
      mul_le_mul_of_nonneg_left (h _) (weight_pos _ _).le
    _ = _ := by rw [mul_left_comm, ← weight_split, sub_add_cancel]

def mode (k : ℤ) : ℂ := (↑(2 * Real.pi * (k:ℝ)) : ℂ) * Complex.I

@[simp] theorem norm_mode (k : ℤ) : ‖mode k‖ = 2 * Real.pi * |(k:ℝ)| := by
  simp only [mode, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem mode_loss {σ : ℝ} (hs : 0 < σ) (k : ℤ) :
    ‖mode k‖ ≤ σ⁻¹ * weight σ k := by
  rw [norm_mode, inv_mul_eq_div]
  apply (le_div_iff₀ hs).mpr
  unfold weight
  rw [mul_right_comm]
  linarith [Real.add_one_le_exp (2 * Real.pi * σ * |(k:ℝ)|)]

theorem Mem.derivative {f : Seq} {ρ σ : ℝ} (hf : Mem ρ f) (hs : 0 < σ) :
    Mem (ρ-σ) (Coeff.diagonal mode f) ∧
    size (ρ-σ) (Coeff.diagonal mode f) ≤ σ⁻¹ * size ρ f :=
  hf.multiplier (mode_loss hs)

end KAM.I.Strip
