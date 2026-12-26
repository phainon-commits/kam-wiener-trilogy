import KAM.III.ProfileCertificatePacking

/-! Coefficient bounds for validating positional encodings. -/
namespace KAM.III.Profile.Certificate

theorem polynomial_coefficient_bound {u v : List ℤ} {U V : ℤ}
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu : ∀ n, |coefficient u n| ≤ U) (hv : ∀ n, |coefficient v n| ≤ V) (n : ℕ) :
    |coefficient (polynomialMul v u) n| ≤ (u.length:ℤ)*U*V := by
  have he : coefficient (polynomialMul v u) n = gridIndex (0+0) (polynomialMul v u) n :=
    by simp [coefficient,gridIndex]
  rw [he,gridIndex_polynomialMul,convolutionInteger_range]
  have hbound (a : ℤ) : |gridIndex 0 v a| ≤ V := by
    unfold gridIndex
    split_ifs with h
    · exact hv _
    · simpa using hV
  have hh : (∑ i ∈ Finset.range u.length, |coefficient u i*gridIndex 0 v (n-(0+i))|) ≤
      ∑ _ ∈ Finset.range u.length, U*V := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul (hu i) (hbound _) (abs_nonneg _) hU
  exact ((Finset.abs_sum_le_sum_abs _ _).trans hh).trans_eq (by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring)

theorem pack_map_mul_right (B x : ℤ) (v : List ℤ) :
    packInt B (v.map (fun y => y*x)) = packInt B v*x := by
  simpa only [mul_comm] using pack_map_mul B x v

theorem packed_convolution_error {B : ℤ} (hB : 0 < B)
    (v u w residual : List ℤ) (D : ℤ)
    (hpack : packInt B u*packInt B v = D*packInt B w+packInt B residual)
    (hconv : ∀ n, 2*|coefficient (polynomialMul v u) n| < B)
    (hsum : ∀ n, 2*|D*coefficient w n+coefficient residual n| < B)
    {R : ℤ} (hR : ∀ n, |coefficient residual n| ≤ R)
    (a b j : ℤ) :
    |D*gridIndex (a+b) w j-convolutionInteger a b j v u| ≤ R := by
  let f := polynomialAdd (w.map (fun x => D*x)) residual
  have he (n : ℕ) : coefficient f n = D*coefficient w n+coefficient residual n := by
    unfold f
    rw [coefficient_add,coefficient_map_mul]
  have hf (n : ℕ) : 2*|coefficient f n| < B := by rw [he]; exact hsum n
  have hp : packInt B (polynomialMul v u) = packInt B f := by
    unfold f
    rw [pack_mul,pack_add,pack_map_mul,hpack]
  have hh := packed_coefficients_equal hB hconv hf hp (j-(a+b)).toNat
  rw [he] at hh
  rw [← gridIndex_polynomialMul]
  unfold gridIndex
  by_cases hj : a+b ≤ j
  · simp only [hj,if_pos]
    change |D*coefficient w (j-(a+b)).toNat-coefficient (polynomialMul v u) (j-(a+b)).toNat| ≤ R
    rw [hh,show ∀ x y : ℤ, x-(x+y) = -y from fun x y => by ring,abs_neg]
    exact hR _
  · simp only [hj,if_neg,mul_zero,sub_zero,abs_zero]
    exact (abs_nonneg (coefficient residual 0)).trans (hR 0)

end KAM.III.Profile.Certificate
