import KAM.I.CoeffKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace KAM.I.Coeff

/-- A sharper bound on a single indexed factor propagates through the whole
product. The other factors retain their coarse bounds. -/
theorem product_one_refined {ι : Type*} [DecidableEq ι] (I : Finset ι) (i : ι)
    (hi : i ∈ I) (f g : ι → ℝ) (V : ℝ) (_hV : 0 ≤ V)
    (hf : ∀ j ∈ I, 0 ≤ f j) (hg : ∀ j ∈ I, 0 ≤ g j)
    (hbound : ∀ j ∈ I, j ≠ i → f j ≤ g j)
    (hsharp : f i ≤ V*g i) :
    (∏ j ∈ I, f j) ≤ V * ∏ j ∈ I, g j := by
  rw [← Finset.prod_erase_mul I f hi, ← Finset.prod_erase_mul I g hi]
  have hrest : (∏ j ∈ I.erase i, f j) ≤ ∏ j ∈ I.erase i, g j := by
    apply Finset.prod_le_prod
    · intro j hj
      exact hf j (Finset.mem_of_mem_erase hj)
    · intro j hj
      exact hbound j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  calc
    _ ≤ (∏ j ∈ I.erase i, g j) * (V*g i) :=
      mul_le_mul hrest hsharp (hf i hi)
        (Finset.prod_nonneg (fun j hj => hg j (Finset.mem_of_mem_erase hj)))
    _ = _ := by ring

/-- Off-resonant inverse bound from a Diophantine lower bound, without
using anything about the other inversion's momentum. -/
theorem inverse_of_divisor_le (τ γ d x X : ℝ) (hτ : 0 ≤ τ)
    (hγ : 0 < γ) (hx : 0 < x) (hX : x ≤ X)
    (hd : γ*x^(-τ) ≤ d) :
    d⁻¹ ≤ X^τ/γ := by
  have hxpow : 0 < x^τ := Real.rpow_pos_of_pos hx _
  have hden : 0 < γ*x^(-τ) := mul_pos hγ (Real.rpow_pos_of_pos hx _)
  have hpos : 0 < d := hden.trans_le hd
  rw [← one_div, le_div_iff₀ hγ]
  have hstep : γ ≤ d*x^τ := by
    have hin := mul_le_mul_of_nonneg_right hd hxpow.le
    rw [Real.rpow_neg hx.le, mul_assoc, inv_mul_cancel₀ hxpow.ne', mul_one] at hin
    exact hin
  have hm : x^τ ≤ X^τ := Real.rpow_le_rpow hx.le hX hτ
  calc
    1/d*γ = γ/d := by ring
    _ ≤ x^τ := (div_le_iff₀ hpos).mpr (by rwa [mul_comm (x^τ)])
    _ ≤ X^τ := hm

/-- When shifted marked frequencies are in the high tail, their two
inversions contribute one factor H. This is the numerical step before
applying the local term bound. -/
theorem inverse_pair_tail (a b M τ H : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hM : 0 < M) (hH : 0 ≤ H)
    (ha' : a ≤ M^τ*Real.sqrt H) (hb' : b ≤ M^τ*Real.sqrt H) :
    a*b ≤ M^(2*τ)*H := by
  have hn : 0 ≤ M^τ*Real.sqrt H := mul_nonneg (Real.rpow_nonneg hM.le _) (Real.sqrt_nonneg _)
  calc
    _ ≤ (M^τ*Real.sqrt H)*(M^τ*Real.sqrt H) := mul_le_mul ha' hb' _hb hn
    _ = (M^τ*M^τ)*(Real.sqrt H)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hH, ← Real.rpow_add hM]; congr 2; ring

end KAM.I.Coeff
