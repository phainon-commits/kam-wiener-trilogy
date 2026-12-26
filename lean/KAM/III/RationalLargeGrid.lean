import KAM.III.RationalSelectionBounds

noncomputable section
namespace KAM.III
open Finset

theorem rational_large_labels_grid_average {ι : Type*} {S : Finset ι} {D : ℕ}
    (lags : ι → Finset ℕ) (label : ι → ℕ → ℚ) (center : ι → ℝ)
    {P U w C : ℝ} (hP : 1 ≤ P) (hU : 0 < U) (hD : 0 < D)
    (hw : 0 ≤ w) (hw' : w ≤ 0.00958) (hN : (S.card:ℝ) ≤ U)
    (hC : 1 ≤ C) (hD' : (D:ℝ) ≤ C*P^(0.156:ℝ))
    (hν : ∀ i ∈ S, ∀ ν ∈ lags i, 1 ≤ ν ∧ ν ≤ D ∧ (label i ν).den ∣ ν)
    (hden : ∀ i ∈ S, ∀ ν ∈ lags i, P^(w+0.00012) ≤ ((label i ν).den:ℝ))
    (hnear : ∀ i ∈ S, ∀ ν ∈ lags i, |((label i ν):ℝ)-center i| ≤ C*P^(-(0.189:ℝ))) :
    (∑ i ∈ S, ((lags i).card:ℝ))/(D:ℝ)/U ≤ (4+16*C^2)*P^(-w-0.00012) := by
  have hBound (i : ι) (hi : i ∈ S) :
      ((lags i).card:ℝ)/(D:ℝ) ≤ (4+16*C^2)*P^(-w-0.00012) :=
    rational_large_labels_paper (label i) hP hD hw hw' hC hD' (hν i hi)
      (hden i hi) (center i) (hnear i hi)
  rw [sum_div]
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := S) hBound) hU.le).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN (by positivity)) hU.le).trans_eq
    (by rw [mul_comm U,mul_div_cancel_right₀ _ hU.ne'])

end KAM.III
