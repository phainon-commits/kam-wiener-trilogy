import KAM.III.LedgerSignedScale
import KAM.III.LedgerRationalCutoff
import KAM.III.RationalCutoffUniform

noncomputable section
namespace KAM.III
open Finset KAM.I KAM.I.Strip

theorem rational_initial_lambda_lower {P L U ν μ : ℝ} (hP : 1 ≤ P)
    (hU : 0 < U) (hu : U^2 ≤ P) (hν : ν=P^μ)
    (hL : P^(1.505-b₀) ≤ L) :
    P^(0.505-b₀+μ) ≤ L*ν/U^2 := by
  have hp := zero_lt_one.trans_le hP
  have hν₀ : 0 ≤ ν := by rw [hν]; positivity
  have hProduct : 0 ≤ L*ν := mul_nonneg ((Real.rpow_nonneg hp.le _).trans hL) hν₀
  calc
    _ = (P^(1.505-b₀)*ν)/P := by
      rw [hν,← Real.rpow_add hp]
      have H := Real.rpow_sub hp (1.505-b₀+μ) 1
      rw [Real.rpow_one] at H
      rw [← H,show 1.505-b₀+μ-1 = 0.505-b₀+μ by ring]
    _ ≤ (L*ν)/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL hν₀) hp.le
    _ ≤ _ := div_le_div_of_nonneg_left hProduct (by positivity) hu

theorem rational_cutoff_width_scale {P β lam C B : ℝ} (hP : 1 ≤ P)
    (_hC : 0 ≤ C) (hB : 1 ≤ B) (hCB : C ≤ B) :
    C*P^lam/(B*P^((lam+β)/5))^5 ≤ P^(-β) := by
  have hp := zero_lt_one.trans_le hP
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hPaux : (P^((lam+β)/5))^5=P^(lam+β) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
    change P^(((lam+β)/5)*(5:ℝ))=P^(lam+β)
    rw [show (lam+β)/5*(5:ℝ)=lam+β by ring]
  rw [mul_pow,hPaux]
  apply (div_le_iff₀ (by positivity)).2
  rw [← mul_assoc,mul_comm (P^(-β)) (B^5),mul_assoc,← Real.rpow_add hp,
    show -β+(lam+β)=lam by ring]
  have H : B ≤ B^5 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hB (show (1:ℕ) ≤ 5 by decide))
  exact mul_le_mul_of_nonneg_right (hCB.trans H) (by positivity)

theorem rational_taylor_insert_budget {P β lam ζ a w μ C N K B : ℝ}
    (hP : 1 ≤ P) (hC : 0 ≤ C) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hB : 0 ≤ B) {Λ η : ℝ} (hΛ : P^(0.505-b₀+μ) ≤ Λ)
    (hη : η=P^(-β)) :
    ((C*P^(a+0.0484+μ-w))*(N*P^(0.00193:ℝ)))*
      ((K*P^((lam+β)/5)+B*P^ζ)/(η*Λ)) ≤
      C*N*(K+B)*P^(β+max ((lam+β)/5) ζ+a+0.0484+0.00193-0.505+b₀-w) := by
  have hp := zero_lt_one.trans_le hP
  have hη₀ : 0 < η := by rw [hη]; positivity
  have hΛ₀ : 0 < Λ := (Real.rpow_pos_of_pos hp _).trans_le hΛ
  let e := max ((lam+β)/5) ζ
  have H₁ : K*P^((lam+β)/5) ≤ K*P^e := mul_le_mul_of_nonneg_left (pow_order hP (le_max_left _ _)) hK
  have H₂ : B*P^ζ ≤ B*P^e := mul_le_mul_of_nonneg_left (pow_order hP (le_max_right _ _)) hB
  have H : K*P^((lam+β)/5)+B*P^ζ ≤ (K+B)*P^e := by linarith only [H₁,H₂,add_mul K B (P^e)]
  calc
    _ ≤ ((C*P^(a+0.0484+μ-w))*(N*P^(0.00193:ℝ)))*
      (((K+B)*P^e)/(η*P^(0.505-b₀+μ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div₀ (by positivity) H (mul_pos hη₀ (by positivity))
        (mul_le_mul_of_nonneg_left hΛ hη₀.le)
    _ = _ := by
      rw [hη]
      have hE : ((C*P^(a+0.0484+μ-w))*(N*P^(0.00193:ℝ)))*
          (((K+B)*P^e)/(P^(-β)*P^(0.505-b₀+μ))) =
          C*N*(K+B)*((P^(a+0.0484+μ-w)*P^(0.00193:ℝ)*P^e)/(P^(-β)*P^(0.505-b₀+μ))) := by ring
      rw [hE,← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_sub hp]
      congr 2
      unfold e
      ring

theorem rational_fine_insert_budget {P A B : ℝ} {z : Ledger.Point} (hz : Ledger.Domain z)
    (hP : 1 ≤ P) :
    (A*P^(0.00193:ℝ))*(B*P^(z.betaExp+z.grid/100000-z.loExp)) =
      A*B*P^(-z.wExp-0.00027) := by
  have hp := zero_lt_one.trans_le hP
  rw [show (A*P^(0.00193:ℝ))*(B*P^(z.betaExp+z.grid/100000-z.loExp)) =
      A*B*(P^(0.00193:ℝ)*P^(z.betaExp+z.grid/100000-z.loExp)) by ring,
    ← Real.rpow_add hp]
  have H := (rational_fine_grid_spread hz).2.2
  rw [show (0.00193:ℝ)+(z.betaExp+z.grid/100000-z.loExp)=-z.wExp-0.00027 by linarith]

end KAM.III