import KAM.II.PacketRange
import KAM.II.PrefixBudget

/-! Beyond P, charge the squared reciprocal chord at P and use
the tail bound only after L. -/
noncomputable section
namespace KAM.II.Window
open KAM.I KAM.I.Strip

variable {ω τ γ r s : ℝ} {N L i j B : ℕ} {w : Window ω N}

def jumpFactor : ℝ := 1+(2*Real.pi)^2
theorem jumpFactor_ge : 1 ≤ jumpFactor := le_add_of_nonneg_right (sq_nonneg _)
theorem jumpFactor_pos : 0 < jumpFactor := zero_lt_one.trans_le jumpFactor_ge

theorem Q_sq_chord (w : Window ω N) :
    (w.Q:ℝ)^2 ≤ jumpFactor*((chord ω w.P)⁻¹)^2 := by
  have hx := w.u.W_le_K w.strict 0
  rw [CF.Pair.W,neg_zero,Real.rpow_zero,one_mul,K_ratio,Real.rpow_zero,div_one] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))

theorem InRange.prefix (hr : w.InRange (r-s) L) (h : Assumptions ω τ γ r s)
    (hj : 0 < j) (hj' : j ≤ N) (hi : 0 < i) (hb : i ≤ B) :
    ((chord ω i)⁻¹)^2 ≤ jumpFactor * ((chord ω (min i w.P:ℕ))⁻¹)^2 *
      (1+(B:ℝ)/j)^(r-s) := by
  have ha : 0 < r-s := by linarith [h.weight]
  have ht : 1 ≤ (1+(B:ℝ)/j)^(r-s) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) ha.le
  rcases le_total i w.P with hiP|hiP
  · rw [min_eq_left hiP]
    exact (le_mul_of_one_le_left (sq_nonneg _) jumpFactor_ge).trans
      (le_mul_of_one_le_right (mul_nonneg jumpFactor_pos.le (sq_nonneg _)) ht)
  rw [min_eq_right hiP]
  apply le_trans _ (mul_le_mul_of_nonneg_right w.Q_sq_chord (zero_le_one.trans ht))
  rcases le_or_gt i L with hiL|hiL
  · have hiQ : i < w.Q := by have := hr.hi; omega
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (w.inv_below hi hiQ) 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) ht)
  have hjL : (j:ℝ) ≤ L := Nat.cast_le.mpr (hj'.trans hr.high.le)
  have he := mul_le_mul_of_nonneg_left (profile_power (by positivity : 0 < (j:ℝ)) ha.le le_rfl hb)
    (h.rho_pos N).le
  rw [← mul_assoc] at he
  exact (h.inv_tail (hr.high.trans hiL)).trans (he.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hjL ha.le)
      (h.rho_pos N).le).trans hr.tail.le) (zero_le_one.trans ht)))

theorem chord_curvature (w : Window ω N) (r : ℝ) (hi : 0 < i) (hp : i ≤ w.P) :
    ((chord ω i)⁻¹)^2 ≤ w.curvature r * (i:ℝ)^(r-2) := by
  have he := w.le_curvature r hp
  have hi' : 0 < (i:ℝ) := by positivity
  rw [K_ratio,← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  rw [Real.rpow_sub hi',Real.rpow_two,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact he

end KAM.II.Window
