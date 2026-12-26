import KAM.I.NewtonDescent
import KAM.I.NewtonHolLimit

/-! Uniform choices of constants for the dyadic continuation. -/
noncomputable section
namespace KAM.I.Shell
open Newton Strip

def radius (L : ℝ) := (1/16 : ℝ)/L
def delta (L : ℝ) := (1/224 : ℝ)/L
def bandCost (r : ℝ) := 2 * Real.exp (4*Real.pi) * (2:ℝ)^r
def K (τ C r : ℝ) := cost τ C (1/224) * bandCost r
def small (τ C r : ℝ) := (1/32) / (K τ C r * ratio τ)
def err (r L x a : ℝ) := bandCost r * x * a * L^(-r)
def outlay (τ C r L x a : ℝ) := K τ C r * x * a * L^(2*τ + 1 - r)

variable {L C τ r x a : ℝ}

theorem radius_pos (hL : 0 < L) : 0 < radius L := by unfold radius; positivity
theorem delta_pos (hL : 0 < L) : 0 < delta L := by unfold delta; positivity
theorem band_pos (r : ℝ) : 0 < bandCost r := by unfold bandCost; positivity
theorem K_pos (τ : ℝ) (hc : 0 < C) (r : ℝ) : 0 < K τ C r :=
  mul_pos (cost_pos τ hc (by norm_num)) (band_pos r)
theorem small_pos (τ : ℝ) (hc : 0 < C) (r : ℝ) : 0 < small τ C r := by
  have h := K_pos τ hc r
  unfold small ratio
  positivity

theorem width_init (L : ℝ) : width (radius L) (delta L) 0 = 2 * radius L := by
  rw [width,loss_zero,radius,delta]
  ring

theorem width_le (hL : 1 ≤ L) : radius L + 14 * delta L ≤ 1 := by
  have h : 0 < L := by linarith
  unfold radius delta
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ h]
  linarith

theorem bill (τ C r x a : ℝ) (hL : 0 < L) :
    cost τ C (delta L) * err r L x a = outlay τ C r L x a := by
  unfold delta err outlay K cost scale
  rw [Real.div_rpow (by norm_num) hL.le,Real.rpow_neg hL.le τ,
    Real.rpow_sub hL,Real.rpow_add hL,Real.rpow_one,mul_comm (2:ℝ) τ,
    Real.rpow_mul hL.le,Real.rpow_two,Real.rpow_neg hL.le r,inv_div, div_inv_eq_mul]
  ring

theorem outlay_le (hL : 1 ≤ L) (hc : 0 < C) (hr : 2*τ + 1 ≤ r)
    (hx : 0 ≤ x) (ha : 0 ≤ a) :
    outlay τ C r L x a ≤ K τ C r * x * a := by
  have h := K_pos τ hc r
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith))

theorem small_product (hτ : 0 ≤ τ) (hc : 0 < C)
    (hx : x ≤ small τ C r) :
    K τ C r * x * ratio τ ≤ 1/32 ∧ K τ C r * x ≤ 1/32 := by
  have ht := ratio_lower hτ
  have hr : 0 < ratio τ := by linarith
  have hk := K_pos τ hc r
  rw [small,le_div_iff₀' (mul_pos hk hr)] at hx
  refine ⟨by linarith,?_⟩
  apply le_of_mul_le_mul_right _ hr
  linarith

end KAM.I.Shell
