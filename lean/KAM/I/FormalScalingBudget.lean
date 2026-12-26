import KAM.I.FormalReciprocalBudget

namespace KAM.I.Coeff

theorem Mask.productWeight_scale {n : ℕ} (S : Mask n) (w : Fin n → ℝ) (M : ℝ) :
    S.productWeight (fun i => M*w i) = M^S.weight*S.productWeight w := by
  induction S with
  | empty => simp [productWeight,weight]
  | snoc S b ih =>
    cases b
    · simp [productWeight,weight,ih]
    · simp [productWeight,weight,ih,pow_succ]; ring

namespace Laurent

/-- Rescale the exponential argument by its own large mode. The constant
term vanishes, so at least one labelled weight pays for the rescaling. -/
theorem WeightedRows.scale_zero {w : Fin n → ℝ} {B M : ℝ}
    {f : Modes (Jet ℂ n)} (hb : body n f=0) (hw : ∀ i, 0 ≤ w i)
    (hB : 0 ≤ B) (hM : 1 ≤ M) (hf : WeightedRows w B f) (c : ℂ)
    (hc : ‖c‖ ≤ M) :
    WeightedRows (fun i => M*w i) B
      (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (embedScalar n c)*f) := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  intro S j
  rw [scalar_single,AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add,Mask.coefficient_scalar_mul,
    norm_mul,S.productWeight_scale]
  by_cases hS : S.weight=0
  · rw [rowVanishing_one hb j S (by omega),norm_zero,mul_zero]
    exact mul_nonneg hB (mul_nonneg (pow_nonneg hM0 _) (S.productWeight_nonneg w hw))
  · have hp : M ≤ M^S.weight := by
      simpa only [pow_one] using pow_le_pow_right₀ hM (show 1 ≤ S.weight by omega)
    calc
      _ ≤ M * (B*S.productWeight w) :=
        mul_le_mul hc (hf S j) (norm_nonneg _) hM0
      _ ≤ M^S.weight*(B*S.productWeight w) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg hB (S.productWeight_nonneg w hw))
      _ = _ := by ring

end Laurent
end KAM.I.Coeff
