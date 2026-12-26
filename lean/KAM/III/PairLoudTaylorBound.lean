import KAM.III.PairLoudPhaseTerms
import KAM.III.PairLoudQuadraticNormal

noncomputable section
namespace KAM.III.History.LoudPhase
open Set Finset

theorem exp_cubic_remainder {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x-(1+x+x^2/2+x^3/6)| ≤ |x|^4 := by
  have H := Real.exp_bound hx (n:=4) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at H
  exact H.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

theorem exp_quadratic_remainder {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x-(1+x+x^2/2)| ≤ |x|^3 := by
  have H := Real.exp_bound hx (n:=3) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at H
  exact H.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

theorem taylorRemainder3_value {b x : ℝ} (hb : b ≠ 0) (hx : |b*x| ≤ 1) :
    |taylorRemainder3 b x| ≤ |b|^3*|x|^4 := by
  have H := exp_cubic_remainder hx
  have h₀ : taylorRemainder3 b x =
      ((1+(b*x)+(b*x)^2/2+(b*x)^3/6)-Real.exp (b*x))/b := by
    unfold taylorRemainder3 exponentialPrimitive
    field_simp
    ring
  rw [h₀,abs_div,abs_sub_comm]
  refine (div_le_div_of_nonneg_right H (abs_nonneg _)).trans_eq ?_
  rw [abs_mul,mul_pow]
  field_simp [abs_ne_zero.mpr hb]

theorem taylorRemainder3_deriv {b x : ℝ} (hb : b ≠ 0) :
    HasDerivAt (taylorRemainder3 b) (1+b*x+(b*x)^2/2-Real.exp (b*x)) x := by
  unfold taylorRemainder3 exponentialPrimitive
  have hd₁ := ((((hasDerivAt_id x).const_mul b).exp).sub_const 1).div_const b
  have hd₂ := (((hasDerivAt_id x).pow 2).const_mul b).div_const 2
  have hd₃ := (((hasDerivAt_id x).pow 3).const_mul (b^2)).div_const 6
  have H := (((hasDerivAt_id x).add hd₂).add hd₃).sub hd₁
  have hEq : 1+b*(2*x)/2+b^2*(3*x^2)/6-(Real.exp (b*x)*b)/b =
      1+b*x+(b*x)^2/2-Real.exp (b*x) := by
    rw [mul_div_cancel_right₀ _ hb]
    ring
  rw [← hEq]
  simpa only [Pi.add_def,Pi.sub_def,Pi.pow_apply,id_eq,pow_one,Nat.cast_ofNat,mul_one,
    show (2:ℕ)-1=1 by decide,show (3:ℕ)-1=2 by decide,Function.comp_apply] using! H

theorem taylorRemainder3_difference {b x y A : ℝ} (hb : b ≠ 0) (_hA : 0 ≤ A)
    (hx : |x| ≤ A) (hy : |y| ≤ A) (hprod : |b| *A ≤ 1) :
    |taylorRemainder3 b y-taylorRemainder3 b x| ≤ |b|^3*A^3*|y-x| := by
  have hz (z : ℝ) (hz : z ∈ Icc (-A) A) : |b*z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hz) (abs_nonneg _)).trans hprod
  have H := (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le (C:=|b|^3*A^3)
    (fun z _ => (taylorRemainder3_deriv (x:=z) hb).hasDerivWithinAt)
    (fun z hz' => by
      rw [Real.norm_eq_abs,abs_sub_comm]
      refine (exp_quadratic_remainder (hz z hz')).trans ?_
      rw [abs_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hz') 3) (by positivity))
    (abs_le.mp hx) (abs_le.mp hy)
  simpa only [Real.norm_eq_abs] using H

end KAM.III.History.LoudPhase
