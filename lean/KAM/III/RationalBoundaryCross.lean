import KAM.III.RationalRegularPiece
import KAM.III.RationalDiscards

noncomputable section
namespace KAM.III
open Classical Set Finset

theorem rational_boundary_crossing_count {U ν : ℕ} (hU : 0 < (U:ℝ))
    (C : Finset ℝ) {S : Finset ℤ}
    (h : ∀ n ∈ S, ¬rationalSameRank (U:=U) C ν n) :
    (S.card:ℝ) ≤ (C.card:ℝ)*(2*ν+1) := by
  apply rational_boundary_points C hU (X:=0) (T:=ν) (Nat.cast_nonneg _) ?_
  intro n hn
  let x := (n:ℝ)/U
  let y := ((n+(ν:ℤ):ℤ):ℝ)/U
  have hy : y=x+(ν:ℝ)/U := by dsimp [x,y]; push_cast; ring
  have hxy : x ≤ y := by rw [hy]; exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hU.le)
  have H := h n hn
  unfold rationalSameRank at H
  dsimp only at H
  by_cases hz : y∈C
  · refine ⟨y,hz,?_⟩
    change |x+0-y| ≤ (ν:ℝ)/U
    rw [hy,show x+0-(x+(ν:ℝ)/U)= -((ν:ℝ)/U) by ring,abs_neg,abs_of_nonneg (by positivity)]
  · have hR : cutRank C x ≠ cutRank C y := fun h₀ => H ⟨hz,h₀⟩
    obtain ⟨e,he,hl,hr⟩ := cutRank_shift_hit hxy hR
    refine ⟨e,he,?_⟩
    change |x+0-e| ≤ (ν:ℝ)/U
    rw [add_zero,abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [hr,hy]

theorem rational_boundary_crossing_power {P U ν : ℕ} {C : ℝ}
    {B : Finset ℝ} {S : Finset ℤ} (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ))
    (hU₀ : (P:ℝ)^(0.5:ℝ) ≤ 2*U) (hC : 0 ≤ C)
    (hB : (B.card:ℝ) ≤ C*(P:ℝ)^(0.120:ℝ)) (hν : (ν:ℝ) ≤ (P:ℝ)^(0.156:ℝ))
    (h : ∀ n ∈ S, ¬rationalSameRank (U:=U) B ν n) :
    (S.card:ℝ)/U ≤ 6*C*(P:ℝ)^(-(0.22:ℝ)) := by
  have hp := zero_lt_one.trans_le hP
  have H := rational_boundary_crossing_count hU B h
  have hOne : 1 ≤ (P:ℝ)^(0.156:ℝ) := Real.one_le_rpow hP (by norm_num)
  have hV : 2*(ν:ℝ)+1 ≤ 3*(P:ℝ)^(0.156:ℝ) := by linarith only [hν,hOne]
  have hInv : 1/(U:ℝ) ≤ 2*(P:ℝ)^(-(0.5:ℝ)) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    exact (div_le_div_iff₀ hU (Real.rpow_pos_of_pos hp _)).2 (by simpa only [one_mul] using hU₀)
  calc
    _ ≤ ((C*(P:ℝ)^(0.120:ℝ))*(3*(P:ℝ)^(0.156:ℝ)))/(U:ℝ) :=
      div_le_div_of_nonneg_right (H.trans (mul_le_mul hB hV (by positivity) (by positivity))) hU.le
    _ ≤ ((C*(P:ℝ)^(0.120:ℝ))*(3*(P:ℝ)^(0.156:ℝ)))*(2*(P:ℝ)^(-(0.5:ℝ))) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = 6*C*(P:ℝ)^(-(0.224:ℝ)) := by
      rw [show ((C*(P:ℝ)^(0.120:ℝ))*(3*(P:ℝ)^(0.156:ℝ)))*(2*(P:ℝ)^(-(0.5:ℝ))) =
        6*C*((P:ℝ)^(0.120:ℝ)*(P:ℝ)^(0.156:ℝ)*(P:ℝ)^(-(0.5:ℝ))) by ring,
        ← Real.rpow_add hp,← Real.rpow_add hp]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by norm_num)) (by positivity)

end KAM.III
