import KAM.III.RationalReverse
import KAM.III.RationalMultiplicity
import KAM.III.LedgerSignedScale

noncomputable section
namespace KAM.III
open KAM.I Finset

namespace SparsePairs
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

include h in
theorem actual_small_label_distance (j : ℕ) {q : ℕ} (hq : 1 ≤ q) (p : ℤ)
    (hlarge : 16 ≤ (h.P (j+1):ℝ)^(0.3:ℝ))
    (hsmall : (q:ℝ) ≤ (h.P (j+1):ℝ)^(0.00972:ℝ)) :
    1/(8*(q:ℝ)^2) ≤ |(p:ℝ)/(q:ℝ)-(h.P (j+1):ℝ)/h.U (j+1)| := by
  apply h.small_label_distance j hq p
  let P := (h.P (j+1):ℝ)
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have H := h.previous_Q j
  have hq' : (q:ℝ)^2 ≤ P^(0.01944:ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall 2).trans_eq ?_
    change (P^(0.00972:ℝ))^2 = _
    rw [← Real.rpow_two,← Real.rpow_mul hp.le]
    norm_num
  have hU := (h.U_square_comparison (j+1)).2
  have HB : 16*(q:ℝ)^2*(h.Q j:ℝ) ≤ P^(0.5:ℝ) := calc
    _ ≤ 16*P^(0.01944:ℝ)*P^(101/602:ℝ) := by gcongr
    _ ≤ (P^(0.3:ℝ))*P^(0.01944:ℝ)*P^(101/602:ℝ) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add hp,← Real.rpow_add hp]
      exact pow_order hP (by norm_num)
  linarith only [HB,hU]

end SparsePairs

theorem rational_large_labels_paper {νs : Finset ℕ} (label : ℕ → ℚ) {D : ℕ}
    {P w C : ℝ} (hP : 1 ≤ P) (hD : 0 < D) (_hw : 0 ≤ w) (hw' : w ≤ 0.00958)
    (hC : 1 ≤ C) (hD' : (D:ℝ) ≤ C*P^(0.156:ℝ))
    (hν : ∀ ν ∈ νs, 1 ≤ ν ∧ ν ≤ D ∧ (label ν).den ∣ ν)
    (hden : ∀ ν ∈ νs, P^(w+0.00012) ≤ ((label ν).den:ℝ))
    (c : ℝ) (hnear : ∀ ν ∈ νs, |((label ν):ℝ)-c| ≤ C*P^(-(0.189:ℝ))) :
    (νs.card:ℝ)/(D:ℝ) ≤ (4+16*C^2)*P^(-w-0.00012) := by
  by_cases hRD : P^(w+0.00012) ≤ (D:ℝ)
  · have H := rational_large_lag_average label hD (pow_pos_of_large hP _) hRD (by positivity)
      hν (fun ν hν' => ⟨hden ν hν',hnear ν hν'⟩)
    refine H.trans ?_
    have hp := zero_lt_one.trans_le hP
    have h₁ : 4/(P^(w+0.00012))=4*P^(-w-0.00012) := by
      rw [show -w-0.00012=-(w+0.00012) by ring,Real.rpow_neg hp.le,div_eq_mul_inv]
    have h₂ : 16*(D:ℝ)*(C*P^(-(0.189:ℝ))) ≤ 16*C^2*P^(-w-0.00012) := by
      calc
        _ ≤ 16*(C*P^(0.156:ℝ))*(C*P^(-(0.189:ℝ))) := by gcongr
        _ = 16*C^2*(P^(0.156:ℝ)*P^(-(0.189:ℝ))) := by ring
        _ ≤ _ := by
          rw [← Real.rpow_add hp]
          exact mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)
    rw [h₁]
    linarith only [h₂]
  · have he : νs = ∅ := by
      refine Finset.not_nonempty_iff_eq_empty.mp ?_
      rintro ⟨ν,hν'⟩
      exact hRD ((hden ν hν').trans (Nat.cast_le.mpr
        ((Nat.le_of_dvd (hν ν hν').1 (hν ν hν').2.2).trans (hν ν hν').2.1)))
    rw [he,card_empty,Nat.cast_zero,zero_div]
    positivity

theorem rational_allowance_average {νs : Finset ℕ} (label : ℕ → ℚ) {D : ℕ} {P γ w C : ℝ}
    (hP : 1 ≤ P) (hD : 0 < D) (_hC : 0 ≤ C)
    (hν : ∀ ν ∈ νs, 1 ≤ ν ∧ ν ≤ D ∧ (label ν).den ∣ ν)
    (hden : ∀ ν ∈ νs, P^γ/C ≤ ((label ν).den:ℝ))
    (hC' : 0 < C) (A : ℚ → ℝ) (cost : ℕ → ℝ)
    (hA : ∀ q ∈ νs.image label, 0 ≤ A q)
    (hSum : (∑ q ∈ νs.image label, A q) ≤ C)
    (hcost : ∀ ν ∈ νs, cost ν ≤ C*P^(-(w-γ+0.0002))*A (label ν)) :
    (∑ ν ∈ νs, cost ν)/(D:ℝ) ≤ C^3*P^(-w-0.0002) := by
  have hp := zero_lt_one.trans_le hP
  have hK : 0 ≤ C*P^(-(w-γ+0.0002)) := by positivity
  have hA' : ∀ q ∈ νs.image label, 0 ≤ C*P^(-(w-γ+0.0002))*A q :=
    fun q hq => mul_nonneg hK (hA q hq)
  have H := lag_fiber_average label cost hD hν hA' hcost
  refine H.trans ?_
  have hDen (q : ℚ) (hq : q ∈ νs.image label) : (q.den:ℝ)⁻¹ ≤ C*P^(-γ) := by
    obtain ⟨ν,hν',rfl⟩ := mem_image.mp hq
    refine (inv_anti₀ (div_pos (pow_pos_of_large hP _) hC') (hden ν hν')).trans_eq ?_
    rw [inv_div,Real.rpow_neg hp.le,div_eq_mul_inv]
  calc
    _ ≤ ∑ q ∈ νs.image label, (C^2*P^(-w-0.0002))*A q := by
      apply sum_le_sum
      intro q hq
      rw [div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left (hDen q hq) (hA' q hq)).trans_eq ?_
      rw [show (C*P^(-(w-γ+0.0002))*A q)*(C*P^(-γ)) =
        C^2*(P^(-(w-γ+0.0002))*P^(-γ))*A q by ring,← Real.rpow_add hp,
        show -(w-γ+0.0002)+(-γ) = -w-0.0002 by ring]
    _ ≤ (C^2*P^(-w-0.0002))*C := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by ring

end KAM.III
