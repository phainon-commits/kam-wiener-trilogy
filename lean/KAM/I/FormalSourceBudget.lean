import KAM.I.FormalScalingBudget
import KAM.I.FormalDerivativeBudget
import KAM.I.FormalPicard

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem expCoefficients_rescale (μ : ℂ) (N : ℕ) (f : Modes (Jet ℂ n)) :
    jetExp (expCoefficients (embedScalar n) μ) N f =
      jetExp (fun p => embedScalar n ((p.factorial : ℂ)⁻¹)) N
        (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (embedScalar n μ)*f) := by
  unfold jetExp
  apply Finset.sum_congr rfl
  intro p _
  simp only [expCoefficients, div_eq_mul_inv, map_mul, mul_pow, map_pow]
  ring

noncomputable def exponentialBudget (n N : ℕ) (B : ℝ) : ℝ :=
  ∑ p ∈ Finset.range N, 2^(2*n)*‖(p.factorial : ℂ)⁻¹‖*(2^(2*n)*B)^p

theorem exponentialBudget_nonneg (n N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ exponentialBudget n N B := by
  unfold exponentialBudget
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem markedWave_coeff (m j : ℤ) (f : Modes (Jet ℂ n)) :
    (AddMonoidAlgebra.single m 1 * f).coeff j = f.coeff (j-m) := by
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, sub_eq_add_neg, add_comm]

theorem markedWave_offset {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (h : HasMomentum k f) (m : ℤ) :
    HasOffset k m (AddMonoidAlgebra.single m 1*f) := by
  intro S j hj
  rw [markedWave_coeff]
  exact h S _ (by omega)

theorem WeightedRows.markedWave {w : Fin n → ℝ} {B : ℝ} {f : Modes (Jet ℂ n)}
    (h : WeightedRows w B f) (m : ℤ) :
    WeightedRows w B (AddMonoidAlgebra.single m 1*f) := by
  intro S j
  rw [markedWave_coeff]
  exact h S _

theorem WeightedRows.markedSource {k : Fin n → ℤ} {w : Fin n → ℝ} {B M : ℝ}
    {f : Modes (Jet ℂ n)} (hg : HasMomentum k f) (hb : body n f=0)
    (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) (hM : 1 ≤ M)
    (hf : WeightedRows w B f) (μ : ℂ) (hμ : ‖μ‖ ≤ M) (m : ℤ) (N : ℕ) :
    WeightedRows (fun i => M*w i) (exponentialBudget n N B)
      (AddMonoidAlgebra.single m 1 * jetExp (expCoefficients (embedScalar n) μ) N f) := by
  rw [expCoefficients_rescale]
  exact (WeightedRows.expSeries ((hasMomentum_scalar k μ).mul hg)
    (fun i => mul_nonneg (zero_le_one.trans hM) (hw i)) hB
    (hf.scale_zero hb hw hB hM μ hμ) _ _).markedWave m

end KAM.I.Coeff.Laurent
