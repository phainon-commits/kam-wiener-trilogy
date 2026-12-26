import KAM.III.Profile
import KAM.I.JetSignInverse

/-! Pointwise estimates for the physical force of the finite periodic phase. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip

theorem phase_force_weight {rot : ℝ} {P : ℕ} {Q L : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : Q ≤ L)
    (herr : err rot (P:ℤ) ≤ Q⁻¹) (p : Phase) (j : ℤ) :
    Wiener.weight r (j*(P:ℤ)) *
        ‖Jet.divisor rot (j*(P:ℤ)) * p.seq j / (↑(2*Real.pi*L) : ℂ)‖ ≤
      (2*Real.pi*(P:ℝ)^r/Q^3) * (Wiener.weight s j * ‖p.seq j‖) := by
  by_cases hj : j = 0
  · simp [hj,p.mean_zero]
  have hP₁ : 1 ≤ (P:ℝ) := by exact_mod_cast hP
  have hj₁ : 1 ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hpj₁ : 1 ≤ |(j:ℝ)| *(P:ℝ) := one_le_mul_of_one_le_of_one_le hj₁ hP₁
  have hD : chord rot (j*(P:ℤ)) ≤ 2*Real.pi*|(j:ℝ)| /Q := by
    have H := err_mul rot j (P:ℤ)
    calc
      _ ≤ 2*Real.pi*err rot (j*(P:ℤ)) := chord_upper _ _
      _ ≤ 2*Real.pi*(|(j:ℝ)| *Q⁻¹) :=
        mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left herr (abs_nonneg _))) (by positivity)
      _ = _ := by ring
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hD 2
  have hL₀ := hQ.trans_le hL
  have hW : Wiener.weight r (j*(P:ℤ)) = |(j:ℝ)| ^r*(P:ℝ)^r := by
    rw [Wiener.weight,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤P),
      max_eq_right hpj₁,Real.mul_rpow (abs_nonneg _) (by positivity)]
  rw [hW,norm_div,norm_mul,Jet.divisor_real,norm_neg]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (chord rot (j*(P:ℤ)))),
    abs_of_pos (by positivity : 0 < 2*Real.pi*L)]
  rw [Wiener.weight,max_eq_right hj₁,s,Real.rpow_add (zero_lt_one.trans_le hj₁),Real.rpow_two]
  calc
    _ ≤ |(j:ℝ)| ^r*(P:ℝ)^r*((2*Real.pi*|(j:ℝ)| /Q)^2*‖p.seq j‖/(2*Real.pi*Q)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hL (by positivity)) |>.trans' (by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsquare (norm_nonneg _)) (by positivity))
    _ = _ := by field_simp

end KAM.III.Profile
