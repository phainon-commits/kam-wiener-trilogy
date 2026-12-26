import KAM.III.FlowRoom

/-! The two or three extra strip derivatives fit inside one reciprocal small rotation. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open Filter KAM.II KAM.III.Moment KAM.III.Lattice
variable {ω p t V x y z m n a e : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j L K : ℕ}

namespace Threshold
variable (d : Threshold p)
include d

theorem bottom (hv : p^(0.5:ℝ) ≤ 2*V) : p^(0.4999:ℝ) ≤ V := by
  have he := ((d.two.mul (Under.power d.one 0.4999)).relax
    (by norm_num [slack] : slack+0.4999 ≤ 0.5)).le
  linarith only [he,hv]

theorem strip_price (hL : (L:ℝ) ≤ High.M p) : Under p (spare L)⁻¹ 0.7101 := by
  have h₁ := d.fee (by norm_num : (0:ℝ) ≤ 65536) (by norm_num)
  have h₂ := (Under.power d.one 0.71).lower (Nat.cast_nonneg L) hL
  rw [spare,c₂,c₁,inv_div]
  convert (h₁.mul h₂).relax (by norm_num [slack] : slack+0.71 ≤ 0.7101) using 1
  ring

theorem strip_pair (hv : p^(0.5:ℝ) ≤ 2*V) (hL : (L:ℝ) ≤ High.M p) :
    (spare L)⁻¹^2 ≤ V*p := by
  have he := (((d.strip_price hL).pow 2).relax
    (by norm_num : (0.7101:ℝ)*((2:ℕ):ℝ) ≤ 0.4999+1)).le
  rw [Real.rpow_add d.pos,Real.rpow_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right (d.bottom hv) d.pos.le)

theorem strip_triple (hv : p^(0.5:ℝ) ≤ 2*V) (hL : (L:ℝ) ≤ High.M p) :
    (spare L)⁻¹^3 ≤ V^3*p := by
  have he := (((d.strip_price hL).pow 3).relax
    (by norm_num : (0.7101:ℝ)*((3:ℕ):ℝ) ≤ 0.4999*((3:ℕ):ℝ)+1)).le
  rw [Real.rpow_add d.pos,Real.rpow_one,Real.rpow_mul d.pos.le,Real.rpow_natCast] at he
  exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Real.rpow_nonneg d.pos.le _) (d.bottom hv) 3) d.pos.le)

theorem slope_price (hv : p^(0.5:ℝ) ≤ 2*V) (hL : (L:ℝ) ≤ High.M p)
    (ht : 0 < t) (ht' : t ≤ 1) :
    firstRate p*(1+(spare L)⁻¹*chartRate p t) ≤ V := by
  have h₁ := d.fee (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  have he := d.curvature.mul (h₁.plus ((d.strip_price hL).mul (d.chart ht.le ht')) d.two)
  exact (he.relax (by norm_num [slack])).le.trans (d.bottom hv)

end Threshold
end KAM.III.Flow
