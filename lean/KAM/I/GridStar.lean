import KAM.I.GridLower
import KAM.I.CoeffExpansion

/-! Passage from a Fourier projection of a positive tree sum to a normalized
coefficient bound on the real test grid. -/
namespace KAM.I.Grid
open KAM.I.Coeff.Packet
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A is the inverse radius constant, w the angular frequency, W the output
weight, D the inverse divisor squared, and g the input Fourier amplitudes.
The Fourier identification is a hypothesis, independent of the size estimate. -/
theorem star_bound {p m : ℕ} {A w W K : ℝ} {D g : ℕ → ℝ} {v : Y} {πq : Y → ℂ}
    (hp : 0 < p) (hm : m ≤ p) (hA : 0 < A) (hw : 0 < w) (hW : 0 < W)
    (hD : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ g i)
    (hK : W*D (p+m)*g p = K/2)
    (hπ : ∀ y, W*‖πq y‖ ≤ ‖y‖)
    (hf : πq ((A*↑(p+m))^m • v) =
      w^m • (∑ t ∈ positiveTerms p m, t.weight D g)) :
    (1/2*(w*(D 1*g 1)/(2*A))^m)*K ≤ (m.factorial : ℝ)*‖v‖ := by
  have hn := hπ ((A*↑(p+m))^m • v)
  rw [hf, norm_smul, Real.norm_of_nonneg (by positivity), norm_smul,
    Real.norm_of_nonneg (by positivity)] at hn
  have he := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (positiveTreeSum_ge_star D g p m hp hD hg) (show 0 ≤ w^m by positivity)) hW.le).trans hn
  have hK' : 0 ≤ K/2 := hK ▸ mul_nonneg (mul_nonneg hW.le (hD _)) (hg _)
  have h1 := hD 1
  have h2 := hg 1
  have hj : (↑(p+m) : ℝ)/2 ≤ p := by
    push_cast
    linarith [show (m:ℝ) ≤ p by exact_mod_cast hm]
  apply le_of_mul_le_mul_left _ (show 0 < (A*↑(p+m))^m by positivity)
  calc
    _ = K/2 * ((↑(p+m):ℝ)/2)^m * w^m * (D 1*g 1)^m := by
      rw [← mul_assoc, mul_comm _ (1/2*(w*(D 1*g 1)/(2*A))^m)]
      simp only [mul_pow, div_pow]
      field_simp
    _ ≤ K/2 * (p:ℝ)^m * w^m * (D 1*g 1)^m := by gcongr
    _ ≤ _ := by
      rw [← hK]
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left he (show 0 ≤ (m.factorial:ℝ) by positivity)).trans ?_)
      · apply le_of_eq
        field_simp
      · exact le_of_eq (by ring)

/-- The highest Fourier mode along the low ray detects a nonzero
coefficient, even after rescaling the argument of the power series. -/
theorem ray_star_nonzero {m : ℕ} {u w : ℝ} {D g : ℕ → ℝ} {v : Y} {πq : Y → ℂ}
    (hw : 0 < w) (hD : ∀ i, 0 ≤ D i) (hg : ∀ i, 0 ≤ g i)
    (hd : 0 < D (1+m)) (hd' : 0 < D 1) (hg' : 0 < g 1) (hz : πq 0 = 0)
    (hf : πq (u^(m+1) • v) = w^m • (∑ t ∈ positiveTerms 1 m, t.weight D g)) :
    v ≠ 0 := by
  intro hv
  rw [hv,smul_zero,hz] at hf
  have hs := positiveTreeSum_ge_star D g 1 m one_pos hD hg
  have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ w^m by positivity)
  rw [← Real.norm_of_nonneg (show 0 ≤ w^m by positivity), ← norm_smul, ← hf, norm_zero] at he
  rw [Real.norm_of_nonneg (show 0 ≤ w^m by positivity)] at he
  exact (not_lt_of_ge he) (by positivity)

end KAM.I.Grid
