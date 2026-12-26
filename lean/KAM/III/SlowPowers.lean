import KAM.III.PairPrevious

/-! Scalar weights for a record preceding the current pair. -/
noncomputable section
namespace KAM.III.Slow

def budget (d δ : ℝ) : Prop :=
  1 ≤ d ∧ d ≤ 4 ∧ 0 ≤ δ ∧ (d-r+2)/2 ≤ δ ∧
    (101/602)*(max 0 (d-r+4)/3.44) ≤ δ ∧
    (101/602)*(max 0 (d-r+3.44)/1.72) ≤ δ

theorem budget_one : budget 1 0 := by norm_num [budget,r,max_def]
theorem budget_two : budget 2 0.0484 := by norm_num [budget,r,max_def]
theorem budget_three : budget 3 0.14 := by norm_num [budget,r,max_def]
theorem budget_four : budget 4 0.496 := by norm_num [budget,r,max_def]

theorem past_power {p q y d δ σ e : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hy : 0 ≤ y) (he : 0 < e)
    (hQ : q^e ≤ 2*p^(101/602:ℝ)) (hσ : y ≤ 2*q^σ)
    (hc : max 0 (d-r+2*σ)/e ≤ 2)
    (hb : (101/602)*(max 0 (d-r+2*σ)/e) ≤ δ) :
    y^2 ≤ 16 * p^δ * q^(r-d) := by
  have hp' := zero_lt_one.trans_le hp
  have hq' := zero_lt_one.trans_le hq
  let a := max 0 (d-r+2*σ)/e
  have ha : 0 ≤ a := div_nonneg (le_max_left _ _) he.le
  have heq : e*a = max 0 (d-r+2*σ) := mul_div_cancel₀ _ he.ne'
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hq'.le _) hQ ha
  rw [← Real.rpow_mul hq'.le,Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hp'.le] at h
  have h' : q^(e*a) ≤ (2:ℝ)^2*p^δ := by
    refine h.trans (mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hp hb)
      (by positivity) (by norm_num))
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
  have he' : σ*2 ≤ e*a+(r-d) := by rw [heq]; linarith [le_max_right 0 (d-r+2*σ)]
  calc
    y^2 ≤ (2*q^σ)^2 := pow_le_pow_left₀ hy hσ _
    _ = (2:ℝ)^2*q^(σ*2) := by rw [mul_pow,Real.rpow_mul hq'.le,Real.rpow_two]
    _ ≤ (2:ℝ)^2*q^(e*a+(r-d)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq he') (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_add hq']
      have hm := mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg hq'.le (r-d))
      linarith only [hm]

theorem ordinary_power {p q y d δ : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hy : 0 ≤ y) (hd : budget d δ)
    (hQ : q^2 ≤ p) (hy' : y ≤ 2*q) :
    y^2 ≤ 16 * p^δ * q^(r-d) := by
  have hp' := zero_lt_one.trans_le hp
  have hq' := zero_lt_one.trans_le hq
  have hb : (2:ℝ) ≤ 2*δ+(r-d) := by linarith [hd.2.2.2.1]
  have he : q^(2*δ) ≤ p^δ := by
    rw [Real.rpow_mul hq'.le,Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) hQ hd.2.2.1
  calc
    y^2 ≤ (2*q)^2 := pow_le_pow_left₀ hy hy' _
    _ = (2:ℝ)^2*q^(2:ℝ) := by rw [mul_pow,Real.rpow_two]
    _ ≤ (2:ℝ)^2*q^(2*δ+(r-d)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq hb) (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_add hq']
      have hm := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hq'.le (r-d))
      linarith only [hm,mul_nonneg (Real.rpow_nonneg hp'.le δ) (Real.rpow_nonneg hq'.le (r-d))]

end KAM.III.Slow
