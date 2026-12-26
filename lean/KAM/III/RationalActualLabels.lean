import KAM.III.RationalPlanLedger
import KAM.III.RationalReverse
import KAM.III.PairPrevious

noncomputable section
namespace KAM.III
open Finset

theorem rational_actual_small_label {ω : ℝ} {hw : Irrational ω} (d : SparsePairs hw) (j : ℕ)
    {q : ℚ} (hLarge : 16 ≤ (d.P (j+1):ℝ)^(0.30:ℝ))
    (hq : (q.den:ℝ) ≤ (d.P (j+1):ℝ)^(0.00972:ℝ))
    (hU : (d.P (j+1):ℝ)^(0.5:ℝ) ≤ 2*(d.U (j+1):ℝ)) :
    1/(8*(q.den:ℝ)^2) ≤ |(q:ℝ)-(d.P (j+1):ℝ)/(d.U (j+1):ℝ)| := by
  let P := (d.P (j+1):ℝ)
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hq₂ : (q.den:ℝ)^2 ≤ P^(0.01944:ℝ) := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2).trans_eq
      (by rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]; norm_num)
  have hQ := d.previous_Q j
  have hBound : 16*(q.den:ℝ)^2*(d.Q j:ℝ) ≤ P^(0.5:ℝ) := calc
    _ ≤ 16*P^(0.01944:ℝ)*P^(101/602:ℝ) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq₂ (by norm_num)) hQ (by positivity) (by positivity)
    _ ≤ P^(0.30:ℝ)*P^(0.01944:ℝ)*P^(101/602:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge (by positivity)) (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; exact pow_order hP (by norm_num)
  have hSize : 8*(q.den:ℝ)^2*(d.Q j:ℝ) ≤ (d.U (j+1):ℝ) := by
    linarith only [hBound.trans hU,show 16*(q.den:ℝ)^2*(d.Q j:ℝ)=2*(8*(q.den:ℝ)^2*(d.Q j:ℝ)) by ring]
  have hRat : (q:ℝ)=(q.num:ℝ)/(q.den:ℝ) := by
    nth_rw 1 [← Rat.num_div_den q]
    push_cast
    rfl
  rw [hRat]
  exact d.small_label_distance j q.den_pos q.num hSize

end KAM.III
