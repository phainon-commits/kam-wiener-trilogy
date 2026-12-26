import KAM.II.CentralShift
import KAM.II.AbelBound

/-! Cumulative weight away from the selected row. Only the quadratic
power of the relative width is needed, even at A = 2. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def distanceIndex (a i : ℕ) := ((i:ℤ)-a).natAbs
def otherCost (r s D : ℝ) := 2^s*(1+shiftCost r s D)^2*spacingConstant

theorem otherCost_pos (r s : ℝ) {D : ℝ} (hd : 0 ≤ D) : 0 < otherCost r s D := by
  have := shiftCost_pos r s hd
  have := spacingConstant_pos
  unfold otherCost
  positivity

variable {ω τ γ r s D : ℝ} {N L a i m : ℕ} {w : Window ω N}

theorem distance_cast (a i : ℕ) : (distanceIndex a i : ℝ) = |(i:ℝ)-a| := by
  rw [distanceIndex,abs_cast,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem neighbor_range (ha : a ∈ centralBand L) (hi : i ∈ (centralBand L).erase a) :
    0 < distanceIndex a i ∧ distanceIndex a i ≤ L := by
  obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hi
  rw [centralBand_iff] at ha hb
  unfold distanceIndex
  omega

namespace Window.Far
theorem relative_width (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s) (m : ℕ) :
    rho ω (r-s) N*(↑(min m L):ℝ)^(r-s) ≤
      height ω (r-s) N L * ((m:ℝ)/L)^2 := by
  have hx := hl.pos
  have hp : 0 ≤ (↑(min m L):ℝ) / L := by positivity
  have ht : (↑(min m L):ℝ)/L ≤ 1 := (div_le_one hx).mpr
    (Nat.cast_le.mpr (min_le_right _ _))
  have hu : ((↑(min m L):ℝ)/L)^(r-s) ≤ ((m:ℝ)/L)^2 := by
    refine (Real.rpow_le_rpow_of_exponent_ge_of_imp hp ht h.weight (by intros; linarith [h.weight])).trans ?_
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ hp (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (min_le_left _ _)) hx.le) 2
  rw [Real.div_rpow (by positivity) hx.le,div_le_iff₀ (by positivity)] at hu
  rw [height,mul_assoc,mul_comm ((L:ℝ)^(r-s))]
  exact mul_le_mul_of_nonneg_left hu (h.rho_pos N).le

theorem neighbors (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (ha : a ∈ centralBand L) (hd : 0 ≤ D) (hwa : 1 ≤ D*centralWeight ω r s N L a)
    (m : ℕ) :
    (∑ i ∈ (centralBand L).erase a, if distanceIndex a i ≤ m then
      centralWeight ω r s N L i else 0) ≤
        otherCost r s D * w.xi (r-s) L + otherCost r s D/(L:ℝ)^2*(m:ℝ)^2 := by
  let S := ((centralBand L).erase a).filter (fun i => distanceIndex a i ≤ m)
  have hp (i) (hi : i ∈ S) : ((i:ℤ)-a).natAbs ≤ min m L := by
    obtain ⟨he,hm⟩ := Finset.mem_filter.mp hi
    exact le_min hm (neighbor_range ha he).2
  have hr := hl.height_pos h
  have hs := spacingConstant_pos
  have ht := translated_prefix w h S a (min m L) hp
  have hb (i) (hi : i ∈ S) :
      centralWeight ω r s N L i ≤
      2^s*(1+shiftCost r s D)^2*((chord ω ((i:ℤ)-a))⁻¹)^2/height ω (r-s) N L := by
    obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hi).1
    refine (weight_upper h N hl.nat hi').trans ?_
    rw [mul_assoc ((2:ℝ)^s)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hl.shifted h ha hd hwa hi' hne) (by positivity)) hr.le
  rw [← Finset.sum_filter]
  apply (Finset.sum_le_sum hb).trans
  rw [← Finset.sum_div,← Finset.mul_sum]
  have hh := ht.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hl.relative_width h m)) hs.le)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity :
      0 ≤ (2:ℝ)^s*(1+shiftCost r s D)^2)) hr.le).trans_eq ?_
  have hx := hl.pos
  unfold otherCost xi
  field_simp

end Window.Far
end KAM.II
