import KAM.II.Envelope

/-! Monotonicity and exact rescaling of the arithmetic payoff. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip
variable {ω τ γ r s x y A b t C P Q : ℝ} {N L : ℕ}

theorem gain_rpow (hx : 0 < x) (A P Q b : ℝ) :
    gain A P Q x * x^b = (P*Q)^2*x^(b-A-2) := by
  rw [gain,mul_assoc,← Real.rpow_add hx,show -A-2+b=b-A-2 by ring]

theorem gain_rpow_mono (hx : 0 < x) (hxy : x ≤ y) (hb : b ≤ A+2) (P Q : ℝ) :
    gain A P Q y * y^b ≤ gain A P Q x * x^b := by
  rw [gain_rpow (hx.trans_le hxy),gain_rpow hx]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) (sq_nonneg _)

theorem gain_mono (hx : 0 < x) (hxy : x ≤ y) (ha : 0 ≤ A) (P Q : ℝ) :
    gain A P Q y ≤ gain A P Q x := by
  simpa only [Real.rpow_zero,mul_one] using gain_rpow_mono hx hxy
    (show (0:ℝ) ≤ A+2 by linarith) P Q

theorem gain_bill (hx : 0 < x) (A P Q : ℝ) :
    gain A P Q x = Q^2*x^(-A)*(P/x)^2 := by
  rw [gain,Real.rpow_sub hx,Real.rpow_two]
  field_simp

theorem gain_sqrt_mono (hx : 0 < x) (hxy : x ≤ y) (ha : 0 ≤ A) (_ht : 0 ≤ t)
    (_hc : 0 ≤ C) (hp : 0 < P) (Q : ℝ) :
    gain A P Q y * Real.sqrt (t*y*C)/P ≤ gain A P Q x * Real.sqrt (t*x*C)/P := by
  have hy := hx.trans_le hxy
  have he (z : ℝ) (hz : 0 < z) :
      gain A P Q z * Real.sqrt (t*z*C) =
        gain A P Q z * z^((1:ℝ)/2) * Real.sqrt (t*C) := by
    rw [show t*z*C=z*(t*C) by ring,Real.sqrt_mul hz.le,Real.sqrt_eq_rpow z,mul_assoc]
  rw [he x hx,he y hy]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (gain_rpow_mono hx hxy (by linarith) P Q) (Real.sqrt_nonneg _)) hp.le

namespace Window
variable (w : Window ω N)

theorem gain_any (h : Assumptions ω τ γ r s) (hl : (N:ℝ)+1 ≤ x) :
    gain (r-s) w.P w.Q x ≤ gainCost (r-s)*rho ω (r-s) N :=
  (gain_mono (first_pos N) hl (by linarith [h.weight]) _ _).trans (w.gain_rho h)

theorem envelope_any (h : Assumptions ω τ γ r s) (hl : (N:ℝ)+1 ≤ x)
    (ht : 0 ≤ t) (hc : 0 ≤ C) :
    gain (r-s) w.P w.Q x * Real.sqrt (t*x*C)/w.P ≤ w.envelope (r-s) t C :=
  (gain_sqrt_mono (first_pos N) hl (by linarith [h.weight]) ht hc w.Ppos _).trans
    (w.gain_envelope ..)

end Window
end KAM.II
