import KAM.II.EnvelopeCrossing

/-! The contribution from the old part of the curvature. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω τ γ r s t x : ℝ} {N : ℕ} (w : Window ω N)

theorem cross_old (h : Assumptions ω τ γ r s) (ht : 0 < t) (ht1 : t ≤ 1)
    (hl : (w.P:ℝ) ≤ x) :
    x/w.Q * (Real.sqrt (t*x*(maxDivisor γ*(w.P:ℝ)^(oldExponent τ r)))/w.P) ≤
      Real.sqrt (maxDivisor γ) * w.crossScore (r-s) t x (w.baseWeight r) := by
  have hx := w.Ppos.trans_le hl
  have hp := w.Ppos
  have hc := maxDivisor_pos γ
  let Y := Real.sqrt (t*x)/w.P
  have hy : 0 ≤ Y := by unfold Y;positivity
  have hy' : Y^2 ≤ x/(w.P:ℝ)^2 := by
    rw [show Y=Real.sqrt (t*x)/w.P by rfl,div_pow,Real.sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hx.le ht1) (sq_nonneg _)
  have hz : Y ≤ w.crossScore (r-s) t x (w.baseWeight r) :=
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (le_mul_of_one_le_right
      (mul_pos ht hx).le (w.baseWeight_ge r))) hp.le).trans (w.cross_root ..)
  have he := packet_cross w.Pge hl w.Qpos h.weight h.old_le.1 h.old_le.2
    hy hy' (w.cross_one ..) hz (w.cross_linear ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (mul_pos ht hx).le,Real.sqrt_mul hc.le,
    Real.sqrt_eq_rpow ((w.P:ℝ)^_),← Real.rpow_mul hp.le,← div_eq_mul_one_div]
  unfold Y
  exact le_of_eq (by ring)

theorem cross_mass (h : Assumptions ω τ γ r s) (ht : 0 < t) (ht1 : t ≤ 1)
    (hl : (w.P:ℝ) ≤ x) (hu : x ≤ w.Q) :
    x/w.Q * (Real.sqrt (t*x*w.curvature r)/w.P) ≤
      Real.sqrt (maxDivisor γ) * w.crossScore (r-s) t x (w.baseWeight r) := by
  have hx := w.Ppos.trans_le hl
  have hz := zero_lt_one.trans_le (w.cross_one (r-s) t x (w.baseWeight r))
  have he : x/w.Q ≤ 1 := (div_le_one w.Qpos).mpr hu
  rcases le_max_iff.mp (w.old_curvature h) with ha|ha
  · have hf := ha.trans (le_max_right (1:ℝ) _)
    apply (mul_le_of_le_one_left (by positivity) he).trans
    apply (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hf (mul_pos ht hx).le)) w.Ppos.le).trans
    exact (w.cross_root ..).trans (le_mul_of_one_le_left hz.le
      (Real.one_le_sqrt.mpr (maxDivisor_ge γ)))
  apply le_trans _ (w.cross_old h ht ht1 hl)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ha (mul_pos ht hx).le)) w.Ppos.le) (by positivity)

end KAM.II.Window
