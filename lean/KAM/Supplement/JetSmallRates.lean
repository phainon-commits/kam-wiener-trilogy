import KAM.Supplement.JetExponent

/-! Rational exponent arithmetic for the small physical displacement case. -/
noncomputable section
namespace KAM.Supplement
open KAM.III

theorem jet_small_power {P Q L : ℕ} (hP : 0 < P) (hL : 0 < L)
    (hQ : (Q:ℝ) ≤ 2*(P:ℝ)^(1.72:ℝ)) (hLlow : (P:ℝ)^(0.8:ℝ) ≤ L) :
    (Q:ℝ)*(P:ℝ)^(-0.004:ℝ)*(P:ℝ)^(-1.147:ℝ)*
      (L:ℝ)*(jetScale P Q L)^2 ≤ 8*(P:ℝ)^(-0.000599:ℝ)*(L:ℝ)^r := by
  let p : ℝ := P
  let q : ℝ := L
  let Q' : ℝ := Q
  let e : ℝ := -0.000599
  have hp : 0 < p := Nat.cast_pos.mpr hP
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr hP
  have hq : 0 < q := Nat.cast_pos.mpr hL
  have hqR : q^(r-1)*q=q^r := by
    conv_lhs => arg 2; rw [← Real.rpow_one q]
    rw [← Real.rpow_add hq,sub_add_cancel]
  have hh (a : ℝ) (hq' : p^a ≤ q) : p^(a*(r-1)) ≤ q^(r-1) := by
    rw [Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow (by positivity) hq' (by norm_num [r])
  have hQ₃ : Q'^3 ≤ 8*p^(5.16:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hQ 3).trans_eq ?_
    rw [mul_pow,← Real.rpow_natCast (p^(1.72:ℝ)) 3,← Real.rpow_mul hp.le]
    norm_num
  change Q'*p^(-0.004:ℝ)*p^(-1.147:ℝ)*q*(jetScale P Q L)^2 ≤ 8*p^e*q^r
  by_cases hlow : q ≤ p^(0.9999:ℝ)
  · rw [jetScale,if_pos hlow]
    have hm : (min (q^2) p)^2 ≤ p^2 :=
      pow_le_pow_left₀ (le_min (sq_nonneg _) hp.le) (min_le_right _ _) _
    have he : ((2*p^(1.72:ℝ))*p^(-0.004:ℝ)*p^(-1.147:ℝ))*p^2 = 2*p^(2.569:ℝ) := by
      rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),← Real.rpow_add hp,← Real.rpow_add hp,
        ← Real.rpow_two p,mul_assoc (2:ℝ),← Real.rpow_add hp]
      norm_num
    have h1 : p^(2.569:ℝ) ≤ p^e*q^(r-1) := by
      calc
        _ ≤ p^(e+0.8*(r-1)) := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num [r,e])
        _ = p^e*p^(0.8*(r-1)) := Real.rpow_add hp _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hh 0.8 hLlow) (by positivity)
    calc
      _ ≤ 2*p^(2.569:ℝ)*q := by
        rw [← he]
        conv_lhs => rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ (by positivity))
            (by positivity)) hm (sq_nonneg _) (by positivity)) hq.le
      _ ≤ 2*(p^e*q^(r-1))*q := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (by norm_num)) hq.le
      _ ≤ _ := by
        rw [mul_assoc (2:ℝ),mul_assoc (p^e),hqR]
        calc
          _ = 2*(p^e*q^r) := rfl
          _ ≤ 8*(p^e*q^r) := mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (by positivity)
          _ = _ := by ring
  · rw [jetScale,if_neg hlow]
    have he : (8*p^(5.16:ℝ))*p^(-0.004:ℝ)*p^(-1.147:ℝ) = 8*p^(4.009:ℝ) := by
      rw [mul_assoc (8:ℝ),mul_assoc (8:ℝ),← Real.rpow_add hp,← Real.rpow_add hp]
      norm_num
    have h1 : p^(4.009:ℝ) ≤ p^e*q^(r-1) := by
      calc
        _ = p^(e+0.9999*(r-1)) := by norm_num [r,e]
        _ = p^e*p^(0.9999*(r-1)) := Real.rpow_add hp _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hh 0.9999 (le_of_not_ge hlow)) (by positivity)
    calc
      _ = Q'^3*p^(-0.004:ℝ)*p^(-1.147:ℝ)*q := by ring
      _ ≤ 8*p^(4.009:ℝ)*q := by
        rw [← he]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hQ₃ (by positivity)) (by positivity)) hq.le
      _ ≤ 8*(p^e*q^(r-1))*q := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (by norm_num)) hq.le
      _ = _ := by rw [mul_assoc (8:ℝ),mul_assoc (p^e),hqR]; ring

end KAM.Supplement
