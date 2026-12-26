import KAM.III.RationalActualB
import KAM.III.RationalMaskLedger

noncomputable section
namespace KAM.III
open KAM.I.Strip Polynomial

theorem rational_mask_value_compare {P σ A B E M : ℝ}
    (hP : 1 ≤ P) (hM : 41 ≤ M) (hσ : -(0.02447:ℝ) ≤ σ)
    (hLate : 4 ≤ P^(0.00053:ℝ)) (hE : E ≤ P^(-(0.025:ℝ)))
    (hA : P^σ/2 ≤ |A|) (hA' : |A| ≤ 40*P^σ)
    (hB : |A-B| ≤ E) :
    P^σ/M ≤ |B| ∧ |B| ≤ M*P^σ := by
  have hp := zero_lt_one.trans_le hP
  have hErr : 4*P^(-(0.025:ℝ)) ≤ P^σ := by
    calc
      _ ≤ P^(0.00053:ℝ)*P^(-(0.025:ℝ)) := mul_le_mul_of_nonneg_right hLate (by positivity)
      _ ≤ _ := by rw [← Real.rpow_add hp]; exact pow_order hP (by linarith)
  have h₀ := (abs_sub_abs_le_abs_sub A B).trans hB
  have h₁ : |B|-|A| ≤ E := (abs_sub_abs_le_abs_sub B A).trans (by rwa [abs_sub_comm])
  constructor
  · have H : P^σ/4 ≤ |B| := by linarith only [hA,hErr,hE,h₀]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)).trans H
  · have H : |B| ≤ 41*P^σ := by linarith only [hA',hErr,hE,h₁,Real.rpow_nonneg hp.le σ]
    exact H.trans (mul_le_mul_of_nonneg_right hM (by positivity))

theorem rational_dyadic_B₀_compare {P U T k : ℝ} (hP : 1 < P) (hU : 0 < U) (hT : 0 < T)
    {q : ℚ} (hq : 0 < rationalLabelSize P U T q)
    (hk : T/2 ≤ |k|) (hk' : |k| ≤ 20*T) :
    let σ := rationalBinExp P (rationalLabelGroup P U T q).2
    P^σ/2 ≤ |rationalTarget P U k q| ∧ |rationalTarget P U k q| ≤ 40*P^σ := by
  let σ := rationalBinExp P (rationalLabelGroup P U T q).2
  have hSize := (rational_plan_label_dyadic hP q hq).2.2
  rw [rational_target_size (zero_lt_one.trans hP) hU hT]
  have hkl : (1/2:ℝ) ≤ |k|/T := (le_div_iff₀ hT).2 (by linarith only [hk])
  have hkh : |k|/T ≤ 20 := (div_le_iff₀ hT).2 hk'
  exact ⟨(show P^σ/2=(1/2)*P^σ by ring).le.trans
    (mul_le_mul hkl hSize.1 (by positivity) (by positivity)),
    (mul_le_mul hkh hSize.2.le hq.le (by norm_num)).trans_eq (by ring)⟩

end KAM.III
