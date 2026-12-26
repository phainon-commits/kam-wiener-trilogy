import KAM.III.ProfileCertificatePartialFractions

/-! The reference scalar in terms of the positive weight sums and cross pairs. -/
noncomputable section
namespace KAM.III.Profile.Certificate

def weightSquares : ℝ := ∑' j, w j^2

def crossProduct (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (1-(d:ℤ)) 0, w j*w (j+d)

theorem referenceCorrelation_zero : referenceCorrelation 0 = weightSquares := by
  unfold referenceCorrelation weightSquares
  apply tsum_congr
  intro j
  rw [add_zero,← pow_two,← sq_abs,signedWeight_abs]

theorem referenceEnergy_zero_pos :
    weightedEnergy referenceSeq = weightSquares +
      2*∑ n ∈ Finset.range 12, (p (n+1):ℝ)*referenceCorrelation (n+1:ℕ) := by
  let f : ℤ → ℝ := fun d => (p d.natAbs:ℝ)*referenceCorrelation d
  have hf : Summable f := by
    apply summable_of_ne_finset_zero (s:=Finset.Icc (-12:ℤ) 12)
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have h : 13 ≤ j.natAbs := by omega
    simp [f,p_outside h]
  have he : Function.Even f := fun j => by
    unfold f
    rw [Int.natAbs_neg,correlation_even]
  have h0 : f 0 = weightSquares := by simp [f,p_zero,referenceCorrelation_zero]
  rw [referenceEnergy_series]
  change (∑' j, f j) = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he hf,h0,two_nsmul,
    tsum_pnat_eq_tsum_succ (f:=fun n : ℕ => f (n:ℤ))]
  have hfin : ∀ n ∉ Finset.range 12, f ((n+1:ℕ):ℤ) = 0 := by
    intro n hn
    have h : 13 ≤ n+1 := by simpa using hn
    change (p (((n+1:ℕ):ℤ).natAbs):ℝ)*_ = 0
    rw [Int.natAbs_natCast,p_outside h,Rat.cast_zero,zero_mul]
  rw [tsum_eq_sum hfin]
  simp only [f,Int.natAbs_natCast,← two_mul]

theorem weightedEnergy_of_weight_sums {M S : ℝ} (hM : mass ≤ M) (hS : weightSquares ≤ S)
    (L : ℕ → ℝ) (hL : ∀ d ∈ Finset.range 12, L (d+1) ≤ crossProduct (d+1)) :
    weightedEnergy referenceSeq ≤ S+
      2*∑ n ∈ Finset.range 12, (p (n+1):ℝ)*(2*M/(n+1:ℕ)^2-2*L (n+1)) := by
  rw [referenceEnergy_zero_pos]
  apply add_le_add hS
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast p_nonneg (n+1))
  rw [signed_weight_correlation (n+1) (Nat.succ_pos n)]
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ((n+1:ℕ):ℝ))
  have hl := hL n hn
  unfold crossProduct at hl
  linarith only [hm,hl]

end KAM.III.Profile.Certificate


