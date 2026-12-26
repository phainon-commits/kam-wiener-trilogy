import KAM.II.WindowGain

/-! Two dimensionless products used to bound the change of a hidden column. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def qFactor (τ γ : ℝ) := (2*Real.pi/γ)^2 * 8^(2*τ)
def lowFactor (τ γ r s : ℝ) :=
  (1+gainCost (r-s))*qFactor τ γ + (γ⁻¹)^2

theorem qFactor_nonneg (τ γ : ℝ) : 0 ≤ qFactor τ γ := by unfold qFactor; positivity

theorem lowFactor_pos {γ : ℝ} (hγ : 0 < γ) (τ r s : ℝ) :
    0 < lowFactor τ γ r s := by
  unfold lowFactor qFactor gainCost
  positivity

theorem reduced_power {P k a b : ℝ} (hp : 0 < P) (hk : 1 ≤ k)
    (hle : P ≤ 8*k) (ha : 0 ≤ a) (hs : a+b ≤ 0) :
    P^a*k^b ≤ 8^a := by
  have hk' := zero_lt_one.trans_le hk
  apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hle ha)
    (Real.rpow_nonneg hk'.le b)).trans
  rw [Real.mul_rpow (by norm_num) hk'.le,mul_assoc,← Real.rpow_add hk']
  exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hk hs)

namespace Window
variable {ω τ γ r s : ℝ} {N : ℕ} (w : Window ω N)

theorem Q_sq (h : Assumptions ω τ γ r s) :
    (w.Q:ℝ)^2 ≤ (2*Real.pi/γ)^2*(w.P:ℝ)^(2*τ) := by
  refine (pow_le_pow_left₀ w.Qpos.le (w.Q_upper h) 2).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast w.Ppos.le,Nat.cast_ofNat,mul_comm τ]

theorem normQ (h : Assumptions ω τ γ r s) :
    (w.Q:ℝ)^2*((N:ℝ)+1)^(1-r) ≤ qFactor τ γ := by
  have hr := reduced_power (a := 2*τ) (b := 1-r) w.Ppos (first_ge N) w.P_le
    (by linarith [h.tau]) (by linarith [h.regular])
  apply (mul_le_mul_of_nonneg_right (w.Q_sq h) (by positivity : 0 ≤ (N+1:ℝ)^(1-r))).trans
  rw [mul_assoc,qFactor]
  exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)

theorem ratioQ (h : Assumptions ω τ γ r s) :
    (w.Q:ℝ)^2*((N:ℝ)+1)^(3-r) ≤ qFactor τ γ * (w.P:ℝ)^2 := by
  have hp := w.Ppos
  have hr := reduced_power (a := 2*τ-2) (b := 3-r) hp (first_ge N) w.P_le
    (by linarith [h.tau]) (by linarith [h.regular])
  rw [Real.rpow_sub hp,Real.rpow_two,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hr
  apply (mul_le_mul_of_nonneg_right (w.Q_sq h) (by positivity : 0 ≤ (N+1:ℝ)^(3-r))).trans
  rw [mul_assoc,qFactor,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hr.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) (by linarith)) (sq_nonneg _)))
    (sq_nonneg _)

end Window
end KAM.II
