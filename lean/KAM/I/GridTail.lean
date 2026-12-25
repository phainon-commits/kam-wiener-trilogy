import KAM.I.GridExtract
import KAM.I.GridBest

/-! Degree separation for the difference between a polynomial and a fitted polynomial. -/
namespace KAM.I.Grid
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Diagonal values of the multilinear data of a polynomial. -/
def diag (A : (d : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin d => X) Y)
    (f : X) (d : ℕ) : Y := A d (fun _ => f)

theorem ray_eval (n : ℕ) (A : (d : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin d => X) Y)
    (f : X) (z : ℝ) :
    ∑ d ∈ Finset.range (n+1), A d (fun _ => z • f) = row (n+1) (diag A f) z := by
  apply Finset.sum_congr rfl
  intro d _
  have he := (A d).toMultilinearMap.map_smul_univ (fun _ => z) (fun _ => f)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  exact he

variable {n : ℕ} {T P : X → Y} {t B : ℝ}

theorem ray_sub {A D : (d : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin d => X) Y}
    (hT : ∀ x, T x = ∑ d ∈ Finset.range (n+1), A d (fun _ => x))
    (hP : ∀ x, P x = ∑ d ∈ Finset.range (n+1), D d (fun _ => x))
    (f : X) (z : ℝ) :
    T (z • f) - P (z • f) = row (n+1) (fun j => diag A f j - diag D f j) z := by
  rw [hT, hP, ray_eval, ray_eval]
  simp only [row, smul_sub, Finset.sum_sub_distrib]

/-- The common bound for the rescaled coefficients on the unit ball. -/
theorem tail_extract {c : X → ℕ → Y} (hT : DegreeLE n T) (hp : DegreeLE n P)
    (h : ∀ f z, T (z • f) - P (z • f) = row (n+1) (c f) z)
    (ht : 0 < t) (f : X) (hf : ‖f‖ ≤ 1) (j : ℕ) (hj : j ≤ n) :
    t^j * ‖c f j‖ ≤ extractCost n * ballError T P t := by
  rw [← Real.norm_of_nonneg (show 0 ≤ t^j by positivity), ← norm_smul]
  apply coeff_bound n (c := fun d => t^d • c f d) _ j hj
  intro z hz hz'
  have hs : row (n+1) (fun d => t^d • c f d) z = row (n+1) (c f) (z*t) := by
    simp only [row, mul_pow, smul_smul]
  rw [hs, ← h]
  have he : ‖(z*t) • f‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans (mul_le_of_le_one_left ht.le hz')
  exact le_csSup (error_bdd (hT.bounded t) hp) ⟨_,he,rfl⟩

theorem tail_sum {c : X → ℕ → Y}
    (h : ∀ f z, T (z • f) - P (z • f) = row (n+1) (c f) z)
    (ht : 0 < t) (he : ∀ f, ‖f‖ ≤ 1 → ∀ j, j ≤ n → t^j * ‖c f j‖ ≤ B) :
    ballError T P t ≤ (n+1:ℝ)*B := by
  apply ballError_le ht.le
  intro x hx
  let f := t⁻¹ • x
  have hf : ‖f‖ ≤ 1 := by
    unfold f
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ ht, mul_one]
    exact hx
  have hs := h f t
  rw [show t • f = x from smul_inv_smul₀ ht.ne' x] at hs
  rw [hs]
  unfold row
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ Finset.range (n+1), B := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact he f hf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by simp

end KAM.I.Grid
