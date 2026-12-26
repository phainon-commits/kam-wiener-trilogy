import KAM.III.RationalBrightTarget

noncomputable section
namespace KAM.III
open KAM.I.Strip Set

theorem rational_near_argument_small {P U C μ w s N δ : ℝ}
    (hP : 1 ≤ P) (hU : 0 < U) (hU₀ : P^(0.5:ℝ) ≤ 2*U)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hw : 0 ≤ w) (hμ : μ ≤ 0.156)
    (hδ : δ ≤ 4*P^(μ-0.5)) (hs : U*|s| ≤ N*P^(-0.437+μ-w))
    (hPbig : 8*C+4*C*N ≤ P^(0.28:ℝ)) :
    δ*(2*C*P^(0.0484:ℝ))+(2*C*P^(0.495:ℝ))*|s| ≤ 1 := by
  have hp := zero_lt_one.trans_le hP
  have h₀ : δ*(2*C*P^(0.0484:ℝ)) ≤ 8*C*P^(-(0.28:ℝ)) := by
    calc
      _ ≤ (4*P^(μ-0.5))*(2*C*P^(0.0484:ℝ)) := mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = (8*C)*(P^(μ-0.5)*P^(0.0484:ℝ)) := by ring
      _ ≤ _ := by rw [← Real.rpow_add hp]; exact mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)
  have hU' : 1/U ≤ 2*P^(-(0.5:ℝ)) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    exact (div_le_div_iff₀ hU (Real.rpow_pos_of_pos hp _)).2 (by simpa only [one_mul] using hU₀)
  have hS : |s| ≤ (2*N)*P^(-0.937+μ-w) := by
    calc
      _ = (U*|s|)*(1/U) := by field_simp [hU.ne']
      _ ≤ (N*P^(-0.437+μ-w))*(2*P^(-(0.5:ℝ))) :=
        mul_le_mul hs hU' (by positivity) (by positivity)
      _ = _ := by
        rw [show (N*P^(-0.437+μ-w))*(2*P^(-(0.5:ℝ)))=(2*N)*(P^(-0.437+μ-w)*P^(-(0.5:ℝ))) by ring,
          ← Real.rpow_add hp]
        congr 2
        ring
  have h₁ : (2*C*P^(0.495:ℝ))*|s| ≤ 4*C*N*P^(-(0.28:ℝ)) := by
    calc
      _ ≤ (2*C*P^(0.495:ℝ))*((2*N)*P^(-0.937+μ-w)) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = (4*C*N)*(P^(0.495:ℝ)*P^(-0.937+μ-w)) := by ring
      _ ≤ _ := by rw [← Real.rpow_add hp]; exact mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)
  refine (add_le_add h₀ h₁).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hPbig (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp,show (0.28:ℝ)+ -0.28=0 by norm_num,Real.rpow_zero]

end KAM.III
