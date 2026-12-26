import KAM.II.WindowCutoff

/-! Cost of inserting one hidden pair. The displacement from
the current insertion has the same bound as an entire hidden tail.
The Diophantine estimate also controls the single quadratic term. -/
noncomputable section
namespace KAM.II.Window
variable {ω τ γ r s L : ℝ} {N : ℕ} (w : Window ω N)

theorem displacement (h : Assumptions ω τ γ r s) (hL : (N:ℝ)+1 ≤ L) :
    L^(-r)*w.budget τ (r-s) L ≤ w.eps r s := by
  have hl := (first_pos N).trans_le hL
  have hr := h.rho_pos N
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hl.le (-r))).trans ?_
  unfold eps
  rw [mul_add,mul_left_comm (L^(-r)) (rho _ _ _),← Real.rpow_add hl,show -r+(r-s) = -s by ring,
    mul_comm (L^(-r))]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (first_pos N) hL (neg_nonpos.mpr h.reg)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (first_pos N) hL
      (neg_nonpos.mpr h.out)) hr.le)

theorem derivative (h : Assumptions ω τ γ r s) (hL : 1 ≤ L) :
    L*(L^(-r)*w.budget τ (r-s) L) ≤ 1 := by
  have hl := zero_lt_one.trans_le hL
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (min_le_left _ _) (Real.rpow_nonneg hl.le (-r))) hl.le).trans ?_
  rw [← Real.rpow_add hl]
  calc
    _ = L^(1+(-r+2*τ)) := by rw [Real.rpow_add hl 1,Real.rpow_one]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith [h.regular])

theorem change (h : Assumptions ω τ γ r s) (hL : (N:ℝ)+1 ≤ L)
    {b c : ℝ} (hb : 0 ≤ b) (he : b ≤ w.eps r s) (hc : L*b ≤ c) :
    L^(-(r-s))*w.budget τ (r-s) L*(L*b) ≤ (lowFactor τ γ r s+c)*rho ω (r-s) N := by
  have hl := (first_pos N).trans_le hL
  have hr := h.rho_pos N
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_right (L^(2*τ)) ((w.Q:ℝ)^2+rho ω (r-s) N*L^(r-s)))
    (Real.rpow_nonneg hl.le (-(r-s)))) (mul_nonneg hl.le hb)
  refine hh.trans ?_
  have hp := (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (w.Q:ℝ)^2*L^(1-(r-s)) by positivity)).trans (w.compare_eps h hL)
  rw [Real.rpow_sub hl,Real.rpow_one] at hp
  rw [Real.rpow_neg hl.le,add_mul]
  calc
    _ = (w.Q:ℝ)^2*(L/L^(r-s))*b+L*b*rho ω (r-s) N := by field_simp
    _ ≤ _ := add_le_add hp (mul_le_mul_of_nonneg_right hc hr.le)

theorem single (h : Assumptions ω τ γ r s) (hL : (N:ℝ)+1 ≤ L) :
    L^(1-r-(r-s))*(w.budget τ (r-s) L)^2 ≤ (lowFactor τ γ r s+1)*rho ω (r-s) N := by
  have hl := (first_pos N).trans_le hL
  have hu := w.budget_pos h hl
  apply le_trans _ (w.change h hL (by positivity) (w.displacement h hL)
    (w.derivative h ((first_ge N).trans hL)))
  rw [show 1-r-(r-s) = -(r-s)+(1+(-r)) by ring,Real.rpow_add hl,Real.rpow_add hl,Real.rpow_one]
  exact le_of_eq (by ring)

theorem near (h : Assumptions ω τ γ r s) (hL : (N:ℝ)+1 ≤ L)
    {C : ℝ} (hc : 0 ≤ C) (hu : L ≤ C*w.cutoff (r-s)) :
    L^(-(r-s))*w.budget τ (r-s) L*(L*w.eps r s) ≤
      (lowFactor τ γ r s+C*lowFactor τ γ r s)*rho ω (r-s) N := by
  apply w.change h hL (w.eps_pos h).le le_rfl
  refine (mul_le_mul_of_nonneg_right hu (w.eps_pos h).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (w.cutoff_eps h) hc

end KAM.II.Window
