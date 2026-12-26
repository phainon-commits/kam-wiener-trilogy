import KAM.I.FormalExp
import KAM.I.FormalWeightAlgebra

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

/-- Uniform reciprocal budget from the exact finite geometric inverse. -/
theorem WeightedRows.reciprocal {k : Fin n → ℤ} {w : Fin n → ℝ} {B : ℝ}
    {f g : Modes (Jet ℂ n)} (hg : HasMomentum k f) (hw : ∀ i, 0 ≤ w i)
    (hB : 0 ≤ B) (hf : WeightedRows w B f) (hb : body n f=1) (hinv : f*g=1) :
    WeightedRows w (∑ p ∈ Finset.range (n+1), (2^(2*n)*(1+B))^p) g := by
  have hnil : (1-f)^(n+1)=0 := body_zero_pow (by simp [hb])
  let G : Modes (Jet ℂ n) := ∑ p ∈ Finset.range (n+1), (1-f)^p
  have he : G*f=1 := by
    simpa only [G, sub_sub_cancel, hnil, sub_zero] using geom_sum_mul_neg (1-f) (n+1)
  have hG : g=G := by
    calc
      _ = (G*f)*g := by rw [he,one_mul]
      _ = _ := by rw [mul_assoc,hinv,mul_one]
  rw [hG]
  have hfsub : WeightedRows w (1+B) (1-f) := by
    rw [sub_eq_add_neg]
    exact (weightedRows_one w hw).add hf.neg
  exact WeightedRows.sum _ _ _ _ (fun p _ => hfsub.pow
    ((hasMomentum_one k).sub hg) hw (by linarith) p)

/-- Finite exponential budget. The argument is already rescaled, so no
degree-independent large-mode factor is inserted by this bound. -/
theorem WeightedRows.expSeries {k : Fin n → ℤ} {w : Fin n → ℝ} {B : ℝ}
    {f : Modes (Jet ℂ n)} (hg : HasMomentum k f) (hw : ∀ i, 0 ≤ w i)
    (hB : 0 ≤ B) (hf : WeightedRows w B f) (c : ℕ → ℂ) (N : ℕ) :
    WeightedRows w
      (∑ p ∈ Finset.range N, 2^(2*n)*‖c p‖*(2^(2*n)*B)^p)
      (jetExp (fun p => embedScalar n (c p)) N f) := by
  unfold jetExp
  exact WeightedRows.sum _ _ _ _ (fun p _ =>
    (weightedRows_scalar w hw (c p)).mul (hasMomentum_scalar k (c p)) hw
      (norm_nonneg _) (pow_nonneg (mul_nonneg (by positivity) hB) _) (hf.pow hg hw hB p))

end KAM.I.Coeff.Laurent
