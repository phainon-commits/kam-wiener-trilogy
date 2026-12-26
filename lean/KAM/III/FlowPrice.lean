import KAM.III.FlowCurrent

/-! The last derivative in the off-lattice current uses r strictly greater than five. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}


variable {A B q b y : ℝ}

def priceCost := 1+(2:ℝ)^r
theorem priceCost_pos : 0 < priceCost := by unfold priceCost; positivity

theorem half_U (h : SparsePairs hw) (j : ℕ) :
    High.H (h.P j) ≤ 2*(h.U j:ℝ) := by
  have hp : 1 ≤ (h.P j:ℝ) := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  refine (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.49999:ℝ) ≤ 1/2)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  have he : (h.P j:ℝ) ≤ 2*(h.U j:ℝ)^2 := by exact_mod_cast (h.P_bounds j).2
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (h.U j:ℝ)]⟩

theorem ratio_cancel (hb : 0 < b) (hy : 0 < y) :
    (y/b)^r*y^(-r) = b^(-r) := by
  rw [Real.div_rpow hy.le hb.le,Real.rpow_neg hy.le,Real.rpow_neg hb.le]
  have h := Real.rpow_pos_of_pos hy r
  field_simp

theorem regular_cost (hb : 0 < b) (hq : 0 < q) (hqb : q ≤ 2*b) (hy : q ≤ y) :
    price r y b * y^(-r) ≤ priceCost*q^(-r) := by
  have hy' := hq.trans_le hy
  have h₀ := Real.rpow_le_rpow_of_nonpos hq hy (by norm_num [r] : -r ≤ 0)
  have h₁ := Real.rpow_le_rpow_of_nonpos hq hqb (by norm_num [r] : -r ≤ 0)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^r)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb.le,← mul_assoc,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero,one_mul] at h₂
  rw [price,priceCost,add_mul,one_mul,ratio_cancel hb hy',add_mul,one_mul]
  exact add_le_add h₀ h₂

theorem extra_cost (hb : 0 < b) (hy : 0 < y) :
    price (r-1) y b * (b+y) ≤ 4*b*price r y b := by
  have hpos := div_pos hy hb
  have h₀ : b+y = b*(1+y/b) := by field_simp
  rw [h₀,mul_left_comm]
  have he : (1+(y/b)^(r-1))*(1+y/b) ≤ 4*(1+(y/b)^r) := by
    have hr : 1 ≤ r := by norm_num [r]
    have h₁ : (y/b)^(r-1)*(y/b) = (y/b)^r := by
      rw [← Real.rpow_add_one hpos.ne',sub_add_cancel]
    rw [add_mul,one_mul,mul_add,mul_one,h₁]
    rcases le_total 1 (y/b) with h|h
    · have h₂ := Real.rpow_le_rpow_of_exponent_le h hr
      rw [Real.rpow_one] at h₂
      linarith [Real.rpow_le_rpow_of_exponent_le h (by linarith : r-1 ≤ r),Real.one_le_rpow h
        (by norm_num [r] : 0 ≤ r)]
    · linarith [Real.rpow_le_one hpos.le h (sub_nonneg.mpr hr),
        Real.rpow_pos_of_pos hpos r]
  exact (mul_le_mul_of_nonneg_left he hb.le).trans_eq (by unfold price; ring)

theorem regular_step (hb : 0 < b) (hq : 0 < q) (hqb : q ≤ 2*b) (hy : q ≤ y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ C) :
    A*price r y b*(B*(y^(-r)*C)) ≤ A*priceCost*B*q^(-r)*C := by
  have h₁ := mul_le_mul_of_nonneg_left (regular_cost hb hq hqb hy)
    (show 0 ≤ A*B*C by positivity)
  linarith only [h₁]

theorem extra_step (hb : 0 < b) (hq : 0 < q) (hqb : q ≤ 2*b) (hy : q ≤ y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ C) :
    A*price (r-1) y b*(B*(b+y)*(y^(-r)*C)) ≤
      4*A*priceCost*B*b*q^(-r)*C := by
  have h₀ := hq.trans_le hy
  have h₁ := mul_le_mul_of_nonneg_right (extra_cost hb h₀)
    (show 0 ≤ A*B*y^(-r)*C by positivity)
  have h₂ := regular_step hb hq hqb hy (show 0 ≤ 4*A*b by positivity) hB hc
  linarith only [h₁,h₂]

end KAM.III.Flow
