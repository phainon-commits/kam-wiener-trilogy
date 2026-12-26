import KAM.II.WindowSmall

/-! Displacement caused by the entire hidden part. Both estimates
are uniform down to s = 0 and at r = 2τ+1. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω τ γ r s L : ℝ} {N : ℕ} (w : Window ω N)

theorem length_eps (h : Assumptions ω τ γ r s) :
    ((N:ℝ)+1)*w.eps r s ≤ lowFactor τ γ r s := by
  let k := (N:ℝ)+1
  have hk : 0 < k := first_pos N
  have hh := h.rho_upper N
  have ht : rho ω (r-s) N*k^(1-s) ≤ (γ⁻¹)^2 := by
    refine (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hk.le (1-s))).trans ?_
    change (γ⁻¹)^2*k^(2*τ-(r-s))*k^(1-s) ≤ _
    rw [mul_assoc,← Real.rpow_add hk]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (first_ge N) (by linarith [h.regular]))
  have he (b M : ℝ) : k*(M*k^(-b)) = M*k^(1-b) := by
    rw [sub_eq_add_neg,Real.rpow_add hk,Real.rpow_one,mul_left_comm]
  change k*((w.Q:ℝ)^2*k^(-r)+rho ω (r-s) N*k^(-s)) ≤ _
  rw [mul_add,he,he,lowFactor]
  exact add_le_add ((w.normQ h).trans (le_mul_of_one_le_left (qFactor_nonneg _ _)
    (le_add_of_nonneg_right (gainCost_pos _).le))) ht

theorem low_eps (h : Assumptions ω τ γ r s) :
    (w.Q:ℝ)^2*((N:ℝ)+1)^(1-(r-s))*w.eps r s ≤ lowFactor τ γ r s*rho ω (r-s) N := by
  let k := (N:ℝ)+1
  let q := (w.Q:ℝ)^2
  let R := rho ω (r-s) N
  have hk : 0 < k := first_pos N
  have hR : 0 < R := h.rho_pos N
  have hp := qFactor_nonneg τ γ
  have he : q*k^(1-(r-s))*w.eps r s =
      q*k^(3-r)*(q*k^(-(r-s)-2))+q*k^(1-r)*R := by
    change q*k^(1-(r-s))*(q*k^(-r)+R*k^(-s)) = _
    have h₁ : k^(1-(r-s))*k^(-r) = k^(3-r)*k^(-(r-s)-2) := by
      rw [← Real.rpow_add hk,← Real.rpow_add hk]; ring_nf
    have h₂ : k^(1-(r-s))*k^(-s) = k^(1-r) := by rw [← Real.rpow_add hk]; ring_nf
    linear_combination q^2*h₁ + q*R*h₂
  have hq : 0 ≤ q := sq_nonneg _
  have hu := mul_le_mul_of_nonneg_right (w.ratioQ h)
    (mul_nonneg hq (Real.rpow_nonneg hk.le (-(r-s)-2)))
  change q*k^(1-(r-s))*w.eps r s ≤ lowFactor τ γ r s * R
  rw [he]
  refine (add_le_add hu (mul_le_mul_of_nonneg_right (w.normQ h) hR.le)).trans ?_
  have heq : qFactor τ γ * (w.P:ℝ)^2*(q*k^(-(r-s)-2)) =
      qFactor τ γ * gain (r-s) w.P w.Q k := by unfold gain q; ring
  rw [heq]
  have hmain := mul_le_mul_of_nonneg_left (w.gain_rho h) hp
  change qFactor τ γ * gain (r-s) w.P w.Q k ≤ qFactor τ γ * (gainCost (r-s)*R) at hmain
  unfold lowFactor
  linarith only [hmain,mul_nonneg (sq_nonneg γ⁻¹) hR.le]

theorem compare_eps (h : Assumptions ω τ γ r s) (hL : (N:ℝ)+1 ≤ L) :
    (w.Q:ℝ)^2*L^(1-(r-s))*w.eps r s ≤ lowFactor τ γ r s*rho ω (r-s) N := by
  apply le_trans _ (w.low_eps h)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (first_pos N) hL (by linarith [h.weight])) (sq_nonneg _))
    (w.eps_pos h).le

end KAM.II.Window
