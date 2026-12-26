import KAM.II.CentralMass

/-! Comparison with the small divisor at the difference from a selected row. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def shiftCost (r s D : ℝ) := 1+2^(r-s)*(D*2^s)

theorem shiftCost_pos (r s : ℝ) {D : ℝ} (hd : 0 ≤ D) : 0 < shiftCost r s D := by
  unfold shiftCost
  positivity

theorem chord_diff (ω : ℝ) (i a : ℤ) :
    chord ω (i-a) ≤ chord ω i + chord ω a := by
  have he : chord ω (i-a) = ‖symbol ω i - symbol ω a‖ := by
    rw [chord,← mul_one ‖symbol _ _‖,← wave_real ω a,← norm_mul]
    simp only [symbol,sub_mul,one_mul,← wave_add,sub_add_cancel]
    ring_nf
  rw [he]
  exact norm_sub_le _ _

theorem shift_inverse {x y z B : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hB : 0 ≤ B) (hh : z ≤ x+y) (hd : (x⁻¹)^2 ≤ B*(y⁻¹)^2) :
    (x⁻¹)^2 ≤ (1+(1+B))^2*(z⁻¹)^2 := by
  have h : x⁻¹ ≤ (1+B)*y⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact hd.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ hx,div_mul_eq_mul_div,one_le_div hz]
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ hx,div_mul_eq_mul_div,one_le_div hy] at h
  -- Use a factor larger than the ratio by one.
  nlinarith

variable {ω τ γ r s D : ℝ} {N L a i : ℕ} {w : Window ω N}

namespace Window.Far

theorem inv_band (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (hi : i ∈ centralBand L) :
    ((chord ω i)⁻¹)^2 ≤ 2^(r-s) * height ω (r-s) N L := by
  have hr := h.rho_pos N
  have hu : (i:ℝ) ≤ 2*L := by exact_mod_cast central_le hi
  apply (h.inv_tail (central_high hl.high hi)).trans
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hu
    (by linarith [h.weight] : 0 ≤ r-s)) hr.le).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hl.pos.le,height,mul_left_comm]

theorem anchor_bound (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (ha : a ∈ centralBand L) (hd : 0 ≤ D) (hwa : 1 ≤ D*centralWeight ω r s N L a) :
    height ω (r-s) N L ≤ D*2^s*((chord ω a)⁻¹)^2 := by
  have hu := hwa.trans (mul_le_mul_of_nonneg_left (weight_upper h N hl.nat ha) hd)
  have hr : 0 < rho ω (r-s) N*(L:ℝ)^(r-s) := hl.height_pos h
  rwa [← mul_div_assoc,one_le_div hr,← mul_assoc] at hu

theorem shifted (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (ha : a ∈ centralBand L) (hd : 0 ≤ D) (hwa : 1 ≤ D*centralWeight ω r s N L a)
    (hi : i ∈ centralBand L) (hne : i ≠ a) :
    ((chord ω i)⁻¹)^2 ≤ (1+shiftCost r s D)^2*((chord ω ((i:ℤ)-a))⁻¹)^2 := by
  have hp := central_pos hl.nat hi
  have hq := central_pos hl.nat ha
  have hh := hl.anchor_bound h ha hd hwa
  unfold shiftCost
  apply shift_inverse (chord_pos h.irr (by omega)) (chord_pos h.irr (by omega : (a:ℤ) ≠ 0))
    (chord_pos h.irr (by omega)) (by positivity) (chord_diff _ _ _)
  refine (hl.inv_band h hi).trans ?_
  rw [mul_assoc ((2:ℝ)^(r-s))]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Window.Far
end KAM.II
