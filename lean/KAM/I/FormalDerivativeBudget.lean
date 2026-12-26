import KAM.I.FormalMomentumClosure

namespace KAM.I.Coeff.Laurent

theorem HasMomentum.derivative_row_norm {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (hk : ∀ i, k i ≠ 0) (a : ℂ) (S : Mask n) (j : ℤ) :
    ‖S.coefficient ((Laurent.derivative (embedScalar n a) f).coeff j)‖ ≤
      (‖a‖*(S.weight : ℝ)*(S.inputProduct k : ℝ))*‖S.coefficient (f.coeff j)‖ := by
  unfold Laurent.derivative
  simp only [← map_intCast (embedScalar n : ℂ →+* Jet ℂ n), ← map_mul]
  apply hf.multiplier_row_norm
  rw [norm_mul, Complex.norm_intCast]
  have hm : (|(S.momentum k)| : ℤ) ≤ (S.weight : ℤ)*S.inputProduct k :=
    S.momentum_le_inputProduct k hk
  have hm' : |(S.momentum k : ℝ)| ≤ (S.weight : ℝ)*(S.inputProduct k : ℝ) := by exact_mod_cast hm
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm' (norm_nonneg _)

end KAM.I.Coeff.Laurent

