import KAM.II.EnvelopeOld

/-! Interpolation for the other residues by raising to A.
The two regimes meet at exponent four. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

variable {P Q L A b Y Z : ℝ}

theorem packet_cross_power (hp : 1 ≤ P) (hl : P ≤ L) (ha : 2 ≤ A)
    (hb : b ≤ 1) (hba : b*A ≤ 4) (hy : 0 ≤ Y) (hy' : Y^2 ≤ L/P^2)
    (hz : 1 ≤ Z) (hyz : Y ≤ Z) :
    (Y*P^(b/2))^A ≤ (L/P)^2 * Z^(A-1) := by
  have hp' := zero_lt_one.trans_le hp
  have hl' := hp'.trans_le hl
  have hz' := zero_lt_one.trans_le hz
  have hh : 1 ≤ L/P := (one_le_div hp').mpr hl
  have ha' : 0 ≤ A := by linarith
  rcases le_total A 4 with h₁|h₁
  · have hs : (Y*P^(b/2))^2 ≤ L/P := by
      rw [mul_pow,← Real.rpow_two (P^_),← Real.rpow_mul hp'.le,
        show b/2*2=b by ring]
      exact (mul_le_mul hy' (Real.rpow_le_self_of_one_le hp hb)
        (by positivity) (by positivity)).trans_eq (by field_simp)
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hz (by linarith)))
    have he := Real.rpow_le_rpow (sq_nonneg _) hs (by positivity : 0 ≤ A/2)
    rw [← Real.rpow_two (Y*_),← Real.rpow_mul (by positivity),show 2*(A/2)=A by ring] at he
    exact he.trans ((Real.rpow_le_rpow_of_exponent_le hh (by linarith : A/2 ≤ 2)).trans_eq
      (Real.rpow_two _))
  have he : (P^(b/2))^A ≤ P^2 := by
    rw [← Real.rpow_mul hp'.le,← Real.rpow_two P]
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  have hu : Y^A ≤ (L/P^2)^2 * Z^(A-1) := by
    have hv : Y^(4:ℝ) ≤ (L/P^2)^2 := by
      rw [show (4:ℝ)=2*2 by norm_num,Real.rpow_mul hy,Real.rpow_two,Real.rpow_two]
      exact pow_le_pow_left₀ (sq_nonneg _) hy' _
    have hf : Y^(A-4) ≤ Z^(A-1) :=
      (Real.rpow_le_rpow hy hyz (by linarith : 0 ≤ A-4)).trans
        (Real.rpow_le_rpow_of_exponent_le hz (by linarith))
    apply le_trans _ (mul_le_mul hv hf (by positivity) (by positivity))
    rw [← Real.rpow_add_of_nonneg hy (by norm_num) (by linarith),
      show 4+(A-4)=A by ring]
  rw [Real.mul_rpow hy (by positivity)]
  exact (mul_le_mul hu he (by positivity) (by positivity)).trans_eq (by field_simp)

theorem packet_cross (hp : 1 ≤ P) (hl : P ≤ L) (hq : 0 < Q) (ha : 2 ≤ A)
    (hb : b ≤ 1) (hba : b*A ≤ 4) (hy : 0 ≤ Y) (hy' : Y^2 ≤ L/P^2)
    (hz : 1 ≤ Z) (hyz : Y ≤ Z) (hu : (L/P)^2*(L/Q)^A ≤ Z) :
    L/Q * (Y*P^(b/2)) ≤ Z := by
  have hp' := zero_lt_one.trans_le hp
  have hl' := hp'.trans_le hl
  have hz' := zero_lt_one.trans_le hz
  rw [← Real.rpow_le_rpow_iff (by positivity) hz'.le (show 0 < A by linarith),
    Real.mul_rpow (by positivity) (by positivity)]
  have he := packet_cross_power hp hl ha hb hba hy hy' hz hyz
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (L/Q)^A)).trans ?_
  rw [← mul_assoc,mul_comm ((L/Q)^A)]
  apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ Z^(A-1))).trans_eq
  rw [mul_comm,← Real.rpow_add_one hz'.ne',sub_add_cancel]

end KAM.II
