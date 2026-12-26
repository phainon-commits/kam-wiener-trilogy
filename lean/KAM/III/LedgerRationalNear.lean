import KAM.III.RationalChordGeometry

noncomputable section
namespace KAM.III
open Finset

theorem rational_near_scaled {P U ν τ T s C a μ w : ℝ}
    (hP : 1 ≤ P) (hU : 0 < U) (hU' : U ≤ P^(0.5:ℝ))
    (hC : 0 ≤ C) (hν : ν=P^μ) (hτ : τ=ν/U)
    (hT : T=P^(0.5-a+w)) (ha : a ≤ 0.01458) (hμ : 0 ≤ μ) (hw : w ≤ 0.00958)
    (hs : |s| ≤ C/P+C*τ*P^(0.0484:ℝ)/T) :
    U* |s| ≤ 2*C*P^(-0.437+μ-w) := by
  have hp := zero_lt_one.trans_le hP
  have h₀ : U*(C/P) ≤ C*P^(-0.437+μ-w) := by
    calc
      _ ≤ P^(0.5:ℝ)*(C/P) := mul_le_mul_of_nonneg_right hU' (by positivity)
      _ = C*P^(-(0.5:ℝ)) := by
        rw [show P^(0.5:ℝ)*(C/P)=C*(P^(0.5:ℝ)/P^(1:ℝ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_sub hp]
        rw [show (0.5:ℝ)-1 = -0.5 by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) hC
  have h₁ : U*(C*τ*P^(0.0484:ℝ)/T) ≤ C*P^(-0.437+μ-w) := by
    calc
      _ = C*(ν*P^(0.0484:ℝ)/T) := by rw [hτ]; field_simp [hU.ne']
      _ = C*P^(μ+0.0484-(0.5-a+w)) := by
        rw [hν,hT,← Real.rpow_add hp,← Real.rpow_sub hp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) hC
  calc
    _ ≤ U*(C/P+C*τ*P^(0.0484:ℝ)/T) := mul_le_mul_of_nonneg_left hs hU.le
    _ ≤ C*P^(-0.437+μ-w)+C*P^(-0.437+μ-w) := by rw [mul_add]; exact add_le_add h₀ h₁
    _ = _ := by ring

theorem rational_near_count {S : Finset ℤ} {P U ν τ T C a μ w : ℝ} {s : ℤ → ℝ}
    (hP : 1 ≤ P) (hU : 0 < U) (hU' : P^(0.5:ℝ) ≤ 2*U)
    (hC : 0 ≤ C) (hν : ν=P^μ) (hτ : τ=ν/U)
    (hT : T=P^(0.5-a+w)) (ha : 0.0145 ≤ a) (hμ : 0 ≤ μ) (hw : w ≤ 0.00958)
    (hJ : ∀ j ∈ S, (j:ℝ)=P*(s j+τ))
    (hS : ∀ j ∈ S, |s j| ≤ C/P+C*τ*P^(0.0484:ℝ)/T) :
    (S.card:ℝ) ≤ (6*C+1)*P^(a+0.0484+μ-w) := by
  have hp := zero_lt_one.trans_le hP
  have hPU : P/U ≤ 2*P^(0.5:ℝ) := by
    have h : P^(0.5:ℝ)*P^(0.5:ℝ)=P := by
      rw [← Real.rpow_add hp,show (0.5:ℝ)+0.5=1 by norm_num,Real.rpow_one]
    apply (div_le_iff₀ hU).2
    calc
      P = P^(0.5:ℝ)*P^(0.5:ℝ) := h.symm
      _ ≤ (2*U)*P^(0.5:ℝ) := mul_le_mul_of_nonneg_right hU' (by positivity)
      _ = _ := by ring
  let e := a+0.0484+μ-w
  have hE : 1 ≤ P^e := Real.one_le_rpow hP (by dsimp [e]; linarith)
  have H (j : ℤ) (hj : j ∈ S) : |(j:ℝ)-P*τ| ≤ 3*C*P^e := by
    rw [hJ j hj,show P*(s j+τ)-P*τ=P*s j by ring,abs_mul,abs_of_pos hp]
    have H' := mul_le_mul_of_nonneg_left (hS j hj) hp.le
    have hEq : P*(C/P)=C := by field_simp [hp.ne']
    rw [mul_add,hEq,hτ] at H'
    have H₁ : P*(C*(ν/U)*P^(0.0484:ℝ)/T) ≤ 2*C*P^e := by
      calc
        _ = (P/U)*(C*ν*P^(0.0484:ℝ)/T) := by ring
        _ ≤ (2*P^(0.5:ℝ))*(C*ν*P^(0.0484:ℝ)/T) :=
          mul_le_mul_of_nonneg_right hPU (by rw [hν,hT]; positivity)
        _ = _ := by
          rw [hν,hT,show (2*P^(0.5:ℝ))*(C*P^μ*P^(0.0484:ℝ)/P^(0.5-a+w)) =
              2*C*(P^(0.5:ℝ)*P^μ*P^(0.0484:ℝ)/P^(0.5-a+w)) by ring,
            ← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_sub hp]
          congr 2
          dsimp [e]
          ring
    linarith only [H',H₁,le_mul_of_one_le_right hC hE]
  have hCount := integer_grid_card (s := S) (D := 6*C*P^e) (by positivity)
    (fun i hi j hj => (abs_sub_le (i:ℝ) (P*τ) (j:ℝ)).trans (by
      rw [abs_sub_comm (P*τ) (j:ℝ)]
      linarith only [H i hi,H j hj]))
  change _ ≤ (6*C+1)*P^e
  exact hCount.trans (by nlinarith only [hE])

end KAM.III
