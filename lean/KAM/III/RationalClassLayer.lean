import KAM.III.RationalSlowClass

noncomputable section
namespace KAM.III
open Polynomial

theorem rational_class_layer_range {P σ M G : ℝ} {b : ℝ[X]} {U : ℕ} {n : ℤ}
    (hP : 1 < P) (hM : 1 ≤ M) (_hG : 0 ≤ G)
    (hM' : M ≤ P^(0.00005:ℝ)) (hG' : M*G ≤ P^(0.00015:ℝ))
    (hσ : -0.02447 ≤ σ)
    (h₁ : P^σ/M ≤ |b.eval ((n:ℝ)/U)|)
    (h₂ : |b.eval ((n:ℝ)/U)| ≤ M*P^σ)
    (h₃ : |b.eval ((n:ℝ)/U)| ≤ G*P^(0.0484:ℝ)) :
    let i := slowClass P b U n
    (paperClassBounds i).1-0.00005 ≤ σ ∧ σ ≤ (paperClassBounds i).2.1+0.00005 := by
  let i := slowClass P b U n
  have hp := zero_lt_one.trans hP
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hBounds := slowClass_bounds P b U n
  dsimp only at hBounds
  change (paperClassBounds i).1-0.00005 ≤ σ ∧ σ ≤ (paperClassBounds i).2.1+0.00005
  constructor
  · by_cases hi : i=0
    · rw [hi]
      norm_num [paperClassBounds]
      linarith only [hσ]
    · have H := (hBounds.1 hi).le.trans (h₂.trans
        (mul_le_mul_of_nonneg_right hM' (Real.rpow_nonneg hp.le _)))
      rw [← Real.rpow_add hp] at H
      have hh := (Real.rpow_le_rpow_left_iff hP).1 H
      linarith only [hh]
  · by_cases hi : i=7
    · rw [hi]
      have H := (div_le_iff₀ hM₀).1 (h₁.trans h₃)
      have H' : P^σ ≤ P^(0.0484+0.00015:ℝ) := by
        rw [Real.rpow_add hp,mul_comm]
        refine H.trans ?_
        rw [show G*P^(0.0484:ℝ)*M=(M*G)*P^(0.0484:ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hG' (Real.rpow_nonneg hp.le _)
      have h7 : (paperClassBounds (7:Fin 8)).2.1=(0.0485:ℝ) := by
        change (paperClassBounds ⟨7,by decide⟩).2.1=_
        norm_num [paperClassBounds]
      rw [h7]
      have hh := (Real.rpow_le_rpow_left_iff hP).1 H' 
      linarith only [hh]
    · have H := (div_le_iff₀ hM₀).1 (h₁.trans (hBounds.2 hi))
      have H' := H.trans (mul_le_mul_of_nonneg_left hM' (Real.rpow_nonneg hp.le _))
      rw [← Real.rpow_add hp] at H'
      exact (Real.rpow_le_rpow_left_iff hP).1 H'

end KAM.III
