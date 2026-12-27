import KAM.Supplement.JetRates

/-! The second and third derivatives of the low physical lift are governed
by the same square-root crossover of the two inverse costs. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III

theorem band_low_power {p q m : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hm₁ : r-4 ≤ m) (hm₂ : m ≤ r) :
    q^m * (min (q^2) p)^2 ≤ p^((m+4-r)/2)*q^r := by
  have hqR : q^(r-m)*q^m = q^r := by rw [← Real.rpow_add hq,sub_add_cancel]
  rcases le_or_gt (q^2) p with hsmall|hlarge
  · rw [min_eq_left hsmall]
    have he : q^m*(q^2)^2 = q^r*q^(m+4-r) := by
      rw [← Real.rpow_add hq,show r+(m+4-r)=m+4 by ring,Real.rpow_add hq,
        show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      ring
    rw [he]
    have hh := Real.rpow_le_rpow (sq_nonneg q) hsmall (by linarith : 0 ≤ (m+4-r)/2)
    rw [← Real.rpow_two q,← Real.rpow_mul hq.le,show 2*((m+4-r)/2)=m+4-r by ring] at hh
    simpa only [mul_comm (q^r)] using mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hq.le r)
  · rw [min_eq_right hlarge.le]
    have hh := Real.rpow_le_rpow hp.le hlarge.le (by linarith : 0 ≤ (r-m)/2)
    rw [← Real.rpow_two q,← Real.rpow_mul hq.le,show 2*((r-m)/2)=r-m by ring] at hh
    have ht := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le ((m+4-r)/2))
    rw [← Real.rpow_add hp,show (m+4-r)/2+(r-m)/2=2 by ring,Real.rpow_two] at ht
    calc
      _ ≤ (p^((m+4-r)/2)*q^(r-m))*q^m := by
        rw [mul_comm (q^m)]
        exact mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hq.le m)
      _ = _ := by rw [mul_assoc,hqR]

theorem band_low_power_two {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q^2 * (min (q^2) p)^2 ≤ p^(0.495:ℝ)*q^r := by
  have h := band_low_power (m := 2) hp hq (by norm_num [r]) (by norm_num [r])
  rw [Real.rpow_two,show ((2:ℝ)+4-r)/2=0.495 by norm_num [r]] at h
  exact h

theorem band_low_power_three {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q^3 * (min (q^2) p)^2 ≤ p^(0.995:ℝ)*q^r := by
  have h := band_low_power (m := 3) hp hq (by norm_num [r]) (by norm_num [r])
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show ((((3:ℕ):ℝ))+4-r)/2=0.995 by norm_num [r]] at h
  exact h

end KAM.Supplement
