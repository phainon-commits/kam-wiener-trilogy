import KAM.II.WindowEps

/-! The comparison scale X. The estimates for X times the
displacement follow from the two preceding products. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip
variable {ω τ γ r s A L : ℝ} {N : ℕ} (w : Window ω N)

theorem root_power (h : Assumptions ω τ γ r s) :
    (((w.Q:ℝ)^2/rho ω (r-s) N)^(1/(r-s)))^(r-s) = (w.Q:ℝ)^2/rho ω (r-s) N := by
  have ha : 0 < r-s := by linarith [h.weight]
  have hr := h.rho_pos N
  rw [← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ ha.ne',Real.rpow_one]

theorem cutoff_power (h : Assumptions ω τ γ r s) :
    (w.Q:ℝ)^2 ≤ rho ω (r-s) N * (w.cutoff (r-s))^(r-s) := by
  rw [← div_le_iff₀' (h.rho_pos N),← w.root_power h]
  have hr := h.rho_pos N
  exact Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith [h.weight])

theorem cutoff_eps (h : Assumptions ω τ γ r s) :
    w.cutoff (r-s) * w.eps r s ≤ lowFactor τ γ r s := by
  let k := (N:ℝ)+1
  let R := rho ω (r-s) N
  let x := ((w.Q:ℝ)^2/R)^(1/(r-s))
  have hr : 0 < R := h.rho_pos N
  have hk : 0 < k := first_pos N
  change max k x * _ ≤ _
  rcases le_total x k with h₁|h₁
  · rw [max_eq_left h₁]
    exact w.length_eps h
  rw [max_eq_right h₁]
  have hx : 0 < x := hk.trans_le h₁
  have he : x = (w.Q:ℝ)^2/R*x^(1-(r-s)) := by
    have hu : x^(r-s) = (w.Q:ℝ)^2/R := w.root_power h
    rw [← hu,← Real.rpow_add hx,show r-s+(1-(r-s))=1 by ring,Real.rpow_one]
  have ht := Real.rpow_le_rpow_of_nonpos hk h₁ (show 1-(r-s) ≤ 0 by linarith [h.weight])
  rw [he]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ (w.Q:ℝ)^2/R)) (w.eps_pos h).le).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hr]
  exact w.low_eps h

theorem cutoff_Q (h : Assumptions ω τ γ r s) :
    w.cutoff (r-s) ≤ (1+(2*Real.pi)^2)*w.Q := by
  have hp := w.Qpos
  have hr := h.rho_pos N
  have ha : 0 < r-s := by linarith [h.weight]
  have hc : 1 ≤ 1+(2*Real.pi)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hc' : 0 < 1+(2*Real.pi)^2 := zero_lt_one.trans_le hc
  apply max_le (w.Q_ge.trans (le_mul_of_one_le_left hp.le hc))
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) ha,
    w.root_power h,Real.mul_rpow hc'.le hp.le]
  have he := w.Q_rho h
  rw [Real.rpow_sub hp,Real.rpow_two,div_le_iff₀ (by positivity)] at he
  rw [div_le_iff₀ hr]
  apply he.trans
  have hc₂ : (2*Real.pi)^2 ≤ (1+(2*Real.pi)^2)^(r-s) := by
    apply (le_add_of_nonneg_left zero_le_one).trans
    exact (Real.rpow_one _).ge.trans (Real.rpow_le_rpow_of_exponent_le hc (by linarith [h.weight]))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂ hr.le)
    (Real.rpow_nonneg hp.le _)).trans_eq (by ring)

end KAM.II.Window
