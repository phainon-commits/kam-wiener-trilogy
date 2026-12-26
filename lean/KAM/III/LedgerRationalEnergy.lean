import KAM.III.LedgerRationalGoal

noncomputable section
namespace KAM.III

theorem rational_diagonal_budget {P d w D : ℝ} (hP : 1 ≤ P) (hD : P^d/2 ≤ D)
    (hd : 0.016 ≤ d) (hw : w ≤ 0.00958) :
    D⁻¹ ≤ 2*P^(-w-0.00008) := by
  have hp := zero_lt_one.trans_le hP
  have H := inv_anti₀ (show 0 < P^d/2 by positivity) hD
  rw [inv_div,div_eq_mul_inv,← Real.rpow_neg hp.le] at H
  exact H.trans (mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by norm_num))

theorem rational_row_energy_budget {P U W y w A B R E X : ℝ}
    (hP : 1 ≤ P) (hU : U^2 ≤ P) (hW : W=P^w)
    (hy : 0 ≤ y) (hA : 0 ≤ A) (hB : 0 ≤ B) (_hR : 0 ≤ R) (hE : 0 ≤ E)
    (hrows : R ≤ A*y*W*U^2) (henergy : E ≤ B*P^(-w-0.00008)/P)
    (hCauchy : X^2 ≤ R*E) :
    X ≤ Real.sqrt (A*B*y)*P^(-(0.00004:ℝ)) := by
  have hp := zero_lt_one.trans_le hP
  have hW' : 0 ≤ W := by rw [hW]; positivity
  have H : X^2 ≤ A*B*y*P^(-(0.00008:ℝ)) := by
    refine hCauchy.trans ((mul_le_mul hrows henergy hE (by positivity)).trans ?_)
    have H' : A*y*W*U^2 ≤ A*y*W*P := mul_le_mul_of_nonneg_left hU (by positivity)
    refine (mul_le_mul_of_nonneg_right H' (by positivity : 0 ≤ B*P^(-w-0.00008)/P)).trans_eq ?_
    rw [hW,show A*y*P^w*P*(B*P^(-w-0.00008)/P)=A*B*y*(P^w*P^(-w-0.00008)) by
      field_simp [hp.ne'],← Real.rpow_add hp,show w+(-w-0.00008)=-(0.00008:ℝ) by ring]
  have hNorm : 0 ≤ Real.sqrt (A*B*y)*P^(-(0.00004:ℝ)) := by positivity
  have hSq : (Real.sqrt (A*B*y)*P^(-(0.00004:ℝ)))^2=A*B*y*P^(-(0.00008:ℝ)) := by
    rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_two (P^(-(0.00004:ℝ))),← Real.rpow_mul hp.le]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) hNorm (H.trans_eq hSq.symm)

end KAM.III
