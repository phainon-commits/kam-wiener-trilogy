import KAM.III.RationalTransmission
import KAM.III.LedgerRationalInsertion

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip

theorem transmitted_phase_budget {P U L τ s N ν μ w : ℝ} (hP : 1 ≤ P) (hU : 0 < U)
    (hU' : P^(0.5:ℝ) ≤ 2*U) (_hL : 0 ≤ L) (hL' : L ≤ lStar P)
    (hN : 0 ≤ N) (hν : ν=P^μ) (hμ : μ ≤ 0.156) (hw : 0 ≤ w)
    (hτ : τ=ν/U) (hs : U*|s| ≤ N*P^(-0.437+μ-w)) :
    L*(P^(-(1.28:ℝ))*|τ+s|+P^(-(1.30:ℝ))*(U*|s|)) ≤
      (2+3*N)*P^(-(0.06:ℝ)) := by
  have hp := zero_lt_one.trans_le hP
  have hν₀ : 0 < ν := by rw [hν]; positivity
  have hτ₀ : 0 < τ := by rw [hτ]; positivity
  have hL₀ : L ≤ P^(1.51538:ℝ) := by
    refine hL'.trans ?_
    unfold lStar kStar
    rw [← Real.rpow_add hp]
    exact pow_order hP (by norm_num [alpha])
  have hτU : τ ≤ 2*P^(μ-0.5) := by
    rw [hτ,hν,Real.rpow_sub hp,← mul_div_assoc]
    apply (div_le_div_iff₀ hU (pow_pos_of_large hP _)).2
    nlinarith only [mul_le_mul_of_nonneg_right hU' (show 0 ≤ P^μ by positivity)]
  have hs' : |s| ≤ N*τ := by
    rw [hτ,← mul_div_assoc]
    apply (le_div_iff₀ hU).2
    rw [mul_comm ((|s|:ℝ))]
    exact hs.trans (by rw [hν]; exact mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) hN)
  have hA : |τ+s| ≤ (1+N)*τ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hτ₀,add_mul,one_mul]
    exact add_le_add le_rfl hs'
  have h₁ : L*(P^(-(1.28:ℝ))*|τ+s|) ≤ (2*(1+N))*P^(-(0.06:ℝ)) := by
    calc
      _ ≤ P^(1.51538:ℝ)*(P^(-(1.28:ℝ))*((1+N)*(2*P^(μ-0.5)))) :=
        mul_le_mul hL₀ (mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left hτU (by positivity)))
          (by positivity)) (by positivity) (by positivity)
      _ = (2*(1+N))*P^(1.51538-1.28+μ-0.5) := by
        rw [show P^(1.51538:ℝ)*(P^(-(1.28:ℝ))*((1+N)*(2*P^(μ-0.5)))) =
          (2*(1+N))*(P^(1.51538:ℝ)*P^(-(1.28:ℝ))*P^(μ-0.5)) by ring,
          ← Real.rpow_add hp,← Real.rpow_add hp,show (1.51538:ℝ)+ -1.28+(μ-0.5)=1.51538-1.28+μ-0.5 by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity)
  have h₂ : L*(P^(-(1.30:ℝ))*(U*|s|)) ≤ N*P^(-(0.06:ℝ)) := by
    calc
      _ ≤ P^(1.51538:ℝ)*(P^(-(1.30:ℝ))*(N*P^(-0.437+μ-w))) :=
        mul_le_mul hL₀ (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity) (by positivity)
      _ = N*P^(1.51538-1.30-0.437+μ-w) := by
        rw [show P^(1.51538:ℝ)*(P^(-(1.30:ℝ))*(N*P^(-0.437+μ-w))) =
          N*(P^(1.51538:ℝ)*P^(-(1.30:ℝ))*P^(-0.437+μ-w)) by ring,
          ← Real.rpow_add hp,← Real.rpow_add hp,
          show (1.51538:ℝ)+ -1.30+(-0.437+μ-w)=1.51538-1.30-0.437+μ-w by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) hN
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem direct_fast_phase_deriv_budget {P U L t C : ℝ} (hP : 1 ≤ P)
    (hU : 0 < U) (hU' : U^2 ≤ P) (_hL : 0 ≤ L) (hL' : L ≤ lStar P)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (L/U)*(2*C*U^3*High.gamma P t) ≤ 2*C*P^(0.011:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  have hGamma := Flow.Under.gamma hP ht ht'
  have hL₀ : L ≤ P^(1.51538:ℝ) := by
    refine hL'.trans ?_
    unfold lStar kStar
    rw [← Real.rpow_add hp]
    exact pow_order hP (by norm_num [alpha])
  calc
    _ = (2*C)*(L*(U^2)*High.gamma P t) := by field_simp [hU.ne']
    _ ≤ (2*C)*(P^(1.51538:ℝ)*P*P^(-(2.5049499:ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hL₀ hU' (by positivity) (by positivity)) hGamma.le hGamma.nn (by positivity))
        (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have H : P^(1.51538:ℝ)*P*P^(-(2.5049499:ℝ))=P^(1.51538+1-2.5049499:ℝ) := by
        rw [show P^(1.51538:ℝ)*P*P^(-(2.5049499:ℝ))=
          P^(1.51538:ℝ)*P^(1:ℝ)*P^(-(2.5049499:ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add hp,← Real.rpow_add hp]
        rfl
      rw [H]
      exact pow_order hP (by norm_num)

end KAM.III
