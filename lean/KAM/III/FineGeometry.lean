import KAM.III.FineVariation

/-! The numerical prerequisites for the fine mask follow uniformly from
the near-shift geometry, even for a fixed widening. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip

structure FineGeometry (p U μ δ ψ₁ ψ₂ : ℝ) : Prop where
  p_ge : 1 ≤ p
  u_lo : p^(0.5:ℝ) ≤ 2*U
  u_hi : U ≤ p^(0.5:ℝ)
  μ_lo : 0 ≤ μ
  μ_hi : μ ≤ 0.25
  dl : 1/2 ≤ U*δ/p^μ
  du : U*δ/p^μ ≤ 2
  left : ψ₁ ∈ Set.Icc (1/2:ℝ) 2
  right : ψ₂ ∈ Set.Icc (1/2:ℝ) 2

namespace FineGeometry
variable {p U μ δ ψ₁ ψ₂ : ℝ} (g : FineGeometry p U μ δ ψ₁ ψ₂)

include g

theorem shift : 1/2*p^(μ-0.5) ≤ δ ∧ δ ≤ 4*p^(μ-0.5) := by
  have hp := zero_lt_one.trans_le g.p_ge
  have hu : 0 < U := by linarith [g.u_lo,Real.rpow_pos_of_pos hp (0.5:ℝ)]
  have hl := (le_div_iff₀ (Real.rpow_pos_of_pos hp μ)).mp g.dl
  have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hp μ)).mp g.du
  have hd : 0 < δ := pos_of_mul_pos_right ((by positivity : (0:ℝ) < 1/2*p^μ).trans_le hl) hu.le
  rw [Real.rpow_sub hp,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor
  · linarith [mul_le_mul_of_nonneg_right g.u_hi hd.le]
  · linarith [mul_le_mul_of_nonneg_right g.u_lo hd.le]

theorem shift_pos : 0 < δ := (mul_pos (by norm_num : (0:ℝ)<1/2)
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le g.p_ge) _)).trans_le g.shift.1

theorem factor : 1/4 ≤ U*δ/p^μ*ψ₁ ∧ U*δ/p^μ*ψ₁ ≤ 4 := by
  have hx : 0 ≤ U*δ/p^μ := by linarith [g.dl]
  constructor
  · exact (by norm_num : (1:ℝ)/4 ≤ 1/2*(1/2)).trans
      (mul_le_mul g.dl g.left.1 (by norm_num) hx)
  · exact (mul_le_mul g.du g.left.2 (by linarith [g.left.1]) (by norm_num)).trans (by norm_num)

theorem chord_offset : |-(Real.log ψ₂-Real.log ψ₁)/δ| ≤ 4*p := by
  have hp := zero_lt_one.trans_le g.p_ge
  have hlog {x : ℝ} (hx : x ∈ Set.Icc (1/2:ℝ) 2) : |Real.log x| ≤ 1 := by
    have hx' : 0 < x := by linarith [hx.1]
    have hi : x⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hx').mpr (by linarith [hx.1])
    have hlo := Real.log_le_sub_one_of_pos (inv_pos.mpr hx')
    rw [Real.log_inv] at hlo
    exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos hx',hx.2]⟩
  rw [abs_div,abs_neg,abs_of_pos g.shift_pos,div_le_iff₀ g.shift_pos]
  have hh : (1:ℝ) ≤ p * p^(μ-0.5) := by
    conv_rhs => lhs; rw [← Real.rpow_one p]
    rw [← Real.rpow_add hp]
    exact Real.one_le_rpow g.p_ge (by linarith [g.μ_lo])
  have hx := mul_le_mul_of_nonneg_left g.shift.1 hp.le
  linarith [abs_sub (Real.log ψ₂) (Real.log ψ₁),hlog g.left,hlog g.right]

theorem small_shift {β w : ℝ} (hb : 0 ≤ β) (hw : 1 ≤ w)
    (hl : 320*w ≤ p^(0.25:ℝ)) :
    δ * (10*p^(-β)/(U*δ/p^μ*ψ₁ / w)) ≤ 1/2 := by
  have hp := zero_lt_one.trans_le g.p_ge
  have h₁ := Real.rpow_le_one_of_one_le_of_nonpos g.p_ge (neg_nonpos.mpr hb)
  have hw' := zero_lt_one.trans_le hw
  have hu : 0 < U*δ/p^μ*ψ₁ := by linarith [g.factor.1]
  have hx := mul_le_mul_of_nonneg_left g.shift.2 hw'.le
  have hy := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hp.le (μ-0.5))
  rw [← Real.rpow_add hp] at hy
  have hβ := Real.rpow_le_one_of_one_le_of_nonpos g.p_ge (show 0.25+(μ-0.5) ≤ 0 by linarith [g.μ_hi])
  have hd := g.shift_pos
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ hw']
  have ht := mul_le_mul_of_nonneg_left h₁ (mul_pos hw' hd).le
  linarith only [hx,hy,hβ,g.factor.1,ht]

end FineGeometry
end KAM.III
