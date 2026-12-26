import KAM.III.ProfileTransitionLift

/-! The high-input part of the paper's relative single-column bound. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip

theorem high_input_resonant_bound (S : Finset ℤ) (h h' : ℝ → ℝ)
    (hh : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') (hper : h 1 = h 0+1)
    {P : ℕ} (hP : 0 < P) (hlarge : (2:ℝ) < (P:ℝ)^(0.004:ℝ))
    {j : ℤ} (hj : (P:ℝ)^(0.995:ℝ) ≤ |(j:ℝ)|)
    (hj' : |(j:ℝ)| ≤ (P:ℝ)^(1.001:ℝ))
    (hS : ∀ n ∈ S, |(n:ℝ)| ≤ (P:ℝ)^(0.001:ℝ))
    (hcard : (S.card:ℝ) ≤ 3*(P:ℝ)^(0.001:ℝ))
    {F : ℝ} (hF : 0 ≤ F) (hder : ∀ x, |h' x-1| ≤ F*(P:ℝ)^(-0.1499:ℝ)) :
    (∑ n ∈ S, (|(n:ℝ)*(P:ℝ)|/|(j:ℝ)|)^r *
      ‖unitCoeff (fun x => wave j (h x)) (n*P)‖) ≤
      1+(63+3*F)*(P:ℝ)^(-0.005:ℝ) := by
  let X : ℝ := P
  let δ := X^(-0.005:ℝ)
  let F' := F*X^(-0.1499:ℝ)
  let R := X^(0.006*r)
  have hX : 0 < X := by dsimp [X]; exact_mod_cast hP
  have hX₁ : 1 ≤ X := by dsimp [X]; exact_mod_cast hP
  have hj₀ : 0 < |(j:ℝ)| := (Real.rpow_pos_of_pos hX _).trans_le hj
  have hjne : j ≠ 0 := by exact_mod_cast (abs_pos.mp hj₀)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hX _
  have hδ' : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX₁ (by norm_num)
  have hsep : 2*δ*|(j:ℝ)| < X := by
    have h' := mul_le_mul_of_nonneg_left hj' (show 0 ≤ 2*δ by positivity)
    refine h'.trans_lt ?_
    have hpow : δ*X^(1.001:ℝ) = X^(0.996:ℝ) := by
      unfold δ
      rw [← Real.rpow_add hX]
      norm_num
    have hpp : X^(0.004:ℝ)*X^(0.996:ℝ) = X := by
      rw [← Real.rpow_add hX,show (0.004:ℝ)+0.996=1 by norm_num,Real.rpow_one]
    rw [mul_assoc,hpow]
    conv_rhs => rw [← hpp]
    exact mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hX _)
  have hr : 0 ≤ r := by norm_num [r]
  have hrow (n) (hn : n ∈ S) : (|(n:ℝ)*X|/|(j:ℝ)|)^r ≤ R := by
    have he : |(n:ℝ)*X|/|(j:ℝ)| ≤ X^(0.006:ℝ) := by
      rw [abs_mul,abs_of_pos hX]
      apply (div_le_iff₀ hj₀).2
      have hh := mul_le_mul_of_nonneg_right (hS n hn) hX.le
      have hh' := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hX.le (0.006:ℝ))
      have h₁ : X^(0.001:ℝ)*X = X^(1.001:ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one X]
        rw [← Real.rpow_add hX]; norm_num
      have h₂ : X^(0.006:ℝ)*X^(0.995:ℝ) = X^(1.001:ℝ) := by rw [← Real.rpow_add hX]; norm_num
      rw [h₁] at hh
      rw [h₂] at hh'
      exact hh.trans hh'
    exact (Real.rpow_le_rpow (by positivity) he hr).trans_eq
      (Real.rpow_mul hX.le (0.006:ℝ) r).symm
  have hh' := resonant_columns_lift S h h' hh hc hper hP hjne hδ hsep
    (by positivity : 0 ≤ R) hder hrow
  refine hh'.trans ?_
  have hc' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
      (by positivity : 0 ≤ R)) (by positivity : 0 ≤ F')) (inv_pos.mpr hδ).le
  have he : 3*X^(0.001:ℝ)*R*F' * δ⁻¹ ≤ 3*F*δ := by
    unfold R F' δ
    rw [← Real.rpow_neg hX.le]
    have he' : 3*X^(0.001:ℝ)*X^(0.006*r)*(F*X^(-0.1499:ℝ))*X^(-(-0.005:ℝ)) =
        (3*F)*X^(0.001+0.006*r-0.1499+0.005) := by
      simp only [neg_neg,Real.rpow_add hX,Real.rpow_sub hX,div_eq_mul_inv,Real.rpow_neg hX.le]
      ring
    rw [he']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num [r]))
      (by positivity)
  have htail : (S.card:ℝ)*R*F'/δ ≤ 3*F*δ :=
    (by simpa only [div_eq_mul_inv] using hc'.trans he)
  have hnear := near_weight_bound hδ.le hδ'
  change (1+δ)^r+(S.card:ℝ)*R*F'/δ ≤ 1+(63+3*F)*δ
  nlinarith only [htail,hnear]

end KAM.III.Profile

