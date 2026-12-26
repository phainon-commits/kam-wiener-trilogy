import KAM.III.ProfileFirstHarmonic
import KAM.I.StripExponential

/-! Exponential coefficients of one Fourier mode. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip

theorem power_single_mode (j : ℤ) (a : ℂ) (n : ℕ) :
    power (spike j a) n = spike ((n:ℤ)*j) (a^n) := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    funext k
    rw [power,ih,spike_conv,spike,spike]
    have he : k-(n:ℤ)*j = j ↔ k = ((n+1:ℕ):ℤ)*j := by
      push_cast
      rw [add_mul,one_mul]
      constructor <;> intro h <;> linarith
    simp only [← he]
    split_ifs <;> simp [pow_succ]

theorem exponential_positive_mode (a : ℂ) (j : ℤ) :
    expSeq (spike 1 a) j = if 0 ≤ j then a^j.toNat/(j.toNat.factorial:ℂ) else 0 := by
  unfold expSeq series expTerm
  simp_rw [power_single_mode,mul_one,Pi.smul_apply,smul_eq_mul]
  by_cases hj : 0 ≤ j
  · rw [if_pos hj,tsum_eq_single j.toNat (fun n hn => ?_)]
    · rw [spike,if_pos (Int.toNat_of_nonneg hj).symm,inv_mul_eq_div]
    · have hh : j ≠ (n:ℤ) := by omega
      rw [spike,if_neg hh,mul_zero]
  · have h (n : ℕ) : j ≠ (n:ℤ) := by omega
    simp [hj,spike,h]

theorem exponential_negative_mode (a : ℂ) (j : ℤ) :
    expSeq (spike (-1) a) j = if j ≤ 0 then a^(-j).toNat/((-j).toNat.factorial:ℂ) else 0 := by
  unfold expSeq series expTerm
  simp_rw [power_single_mode,mul_neg_one,Pi.smul_apply,smul_eq_mul]
  by_cases hj : j ≤ 0
  · rw [if_pos hj,tsum_eq_single (-j).toNat (fun n hn => ?_)]
    · rw [spike,if_pos (by omega : j = -(((-j).toNat:ℕ):ℤ)),inv_mul_eq_div]
    · rw [spike,if_neg (by omega : j ≠ -(n:ℤ)),mul_zero]
  · have h (n : ℕ) : j ≠ -(n:ℤ) := by omega
    simp [hj,spike,h]

end KAM.III.Profile
