import KAM.Supplement.JetAsymptotic

/-! Powers for the refined column bound, with the linear comparison on the
same physical force. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III
open Wiener (X proj)

theorem jet_scale_budget {P Q L : ℕ} (hP : 0 < P) (hL : 0 < L)
    (hQ : (Q:ℝ) ≤ 2*(P:ℝ)^(1.72:ℝ)) :
    (L:ℝ)^2*(jetScale P Q L)^2 ≤ 4*(P:ℝ)^(0.495:ℝ)*(L:ℝ)^r := by
  let p : ℝ := P
  let q : ℝ := L
  have hp : 0 < p := Nat.cast_pos.mpr hP
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr hP
  have hq : 0 < q := Nat.cast_pos.mpr hL
  have hqR : q^(r-2)*q^2 = q^r := by
    rw [← Real.rpow_two q,← Real.rpow_add hq,sub_add_cancel]
  have hq6 : q^2*(q^2)^2 = q^r*q^(0.99:ℝ) := by
    rw [← Real.rpow_add hq,show r+(0.99:ℝ)=6 by norm_num [r],
      show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    ring
  change q^2*(jetScale P Q L)^2 ≤ 4*p^(0.495:ℝ)*q^r
  by_cases hlow : q ≤ p^(0.9999:ℝ)
  · rw [jetScale,if_pos hlow]
    change q^2*(min (q^2) p)^2 ≤ _
    rcases le_or_gt (q^2) p with hsmall|hlarge
    · rw [min_eq_left hsmall,hq6]
      have hh := Real.rpow_le_rpow (sq_nonneg q) hsmall (by norm_num : (0:ℝ) ≤ 0.495)
      rw [← Real.rpow_two q,← Real.rpow_mul hq.le,show 2*(0.495:ℝ)=0.99 by norm_num] at hh
      have ht := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hq.le r)
      have hR : 0 ≤ p^(0.495:ℝ)*q^r := by positivity
      nlinarith only [ht,hR]
    · rw [min_eq_right hlarge.le]
      have hh := Real.rpow_le_rpow hp.le hlarge.le (by norm_num : (0:ℝ) ≤ 1.505)
      rw [← Real.rpow_two q,← Real.rpow_mul hq.le,show 2*(1.505:ℝ)=r-2 by norm_num [r]] at hh
      have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ p^(0.495:ℝ) by positivity)
      rw [← Real.rpow_add hp,show (0.495:ℝ)+1.505=2 by norm_num,Real.rpow_two] at ht
      calc
        _ ≤ (p^(0.495:ℝ)*q^(r-2))*q^2 := by
          rw [mul_comm (q^2)]
          exact mul_le_mul_of_nonneg_right ht (sq_nonneg q)
        _ = p^(0.495:ℝ)*q^r := by rw [mul_assoc,hqR]
        _ ≤ _ := by nlinarith only [show 0 ≤ p^(0.495:ℝ)*q^r by positivity]
  · rw [jetScale,if_neg hlow]
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) (le_of_not_ge hlow)
      (by norm_num [r] : 0 ≤ r-2)
    rw [← Real.rpow_mul hp.le] at hh
    have ha := Real.rpow_le_rpow_of_exponent_le hp₁
      (by norm_num [r] : (3.44:ℝ) ≤ 0.495+0.9999*(r-2))
    rw [Real.rpow_add hp] at ha
    have hb : (Q:ℝ)^2 ≤ 4*p^(3.44:ℝ) := by
      refine (pow_le_pow_left₀ (by positivity) hQ 2).trans_eq ?_
      rw [mul_pow,← Real.rpow_two (p^(1.72:ℝ)),← Real.rpow_mul hp.le]
      norm_num
    have hc := ha.trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ p^(0.495:ℝ)))
    calc
      _ ≤ q^2*(4*(p^(0.495:ℝ)*q^(r-2))) := mul_le_mul_of_nonneg_left
        (hb.trans (mul_le_mul_of_nonneg_left hc (by norm_num))) (sq_nonneg q)
      _ = _ := by rw [show q^2*(4*(p^(0.495:ℝ)*q^(r-2))) =
        4*p^(0.495:ℝ)*(q^(r-2)*q^2) by ring,hqR]

end KAM.Supplement
