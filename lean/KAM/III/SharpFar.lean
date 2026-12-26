import KAM.III.PairFarScore

/-! Keep the spare power in the large-carrier packet estimate. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem tail_exponent_small :
    2 + 1.72*r - 0.7525 + (alpha+0.0008)*(-r-1.5) ≤ -c₀ := by norm_num [r,alpha,c₀]

theorem further_score {p q L : ℝ} (hp₁ : 1 ≤ p) (hq : 0 < q)
    (hqP : q ≤ 2*p^(1.72:ℝ)) (hL : lStar p ≤ L) :
    gain r p q L * (Real.sqrt (L*(4*p^(0.495:ℝ)))/p) ≤
      (2*(2:ℝ)^r)*q^(2-r)*p^(-c₀) := by
  have hp := zero_lt_one.trans_le hp₁
  have hl := (lStar_pos hp).trans_le hL
  have hqbound : q^r ≤ (2:ℝ)^r*p^(1.72*r) := by
    have hh := Real.rpow_le_rpow hq.le hqP (by norm_num [r] : 0≤r)
    change q^r ≤ (2*p^(1.72:ℝ))^r at hh
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← Real.rpow_mul hp.le] at hh
    exact hh
  have hdec : L^(-r-1.5) ≤ (lStar p)^(-r-1.5) :=
    Real.rpow_le_rpow_of_nonpos (lStar_pos hp) hL (by norm_num [r])
  have hshape : gain r p q L * (Real.sqrt (L*(4*p^(0.495:ℝ)))/p) =
      (2*q^(2-r))*q^r * (p^(2-0.7525:ℝ)*L^(-r-1.5)) := by
    have he : Real.sqrt (4:ℝ) = 2 := by
      rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [gain,Real.sqrt_mul hl.le,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),he,
      Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
      show (0.495:ℝ)*(1/2)=0.2475 by norm_num,mul_pow]
    have hLp : L^(-r-2)*L^(1/2:ℝ) = L^(-r-1.5) := by
      rw [← Real.rpow_add hl]
      congr 1
      ring
    have hQp : q^(2-r)*q^r = q^2 := by
      rw [← Real.rpow_add hq,show (2-r)+r=2 by ring,Real.rpow_two]
    have hPp : p^2*p^(0.2475:ℝ)/p = p^(2-0.7525:ℝ) := by
      calc
        _ = (p^(2:ℝ)*p^(0.2475:ℝ))/p^(1:ℝ) := by rw [Real.rpow_two,Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hp,← Real.rpow_sub hp]
          congr 1
          norm_num
    rw [← hLp,show 2*q^(2-r)*q^r=2*(q^(2-r)*q^r) by ring,hQp,← hPp]
    ring
  change gain r p q L * (Real.sqrt (L*(4*p^(0.495:ℝ)))/p) ≤ (2*(2:ℝ)^r)*q^(2-r)*p^(-c₀)
  rw [hshape]
  calc
    _ ≤ (2*q^(2-r))*((2:ℝ)^r*p^(1.72*r)) *
        (p^(2-0.7525:ℝ)*(lStar p)^(-r-1.5)) := by gcongr
    _ = (2*(2:ℝ)^r)*q^(2-r)*p^(2 + 1.72*r - 0.7525 + (alpha+0.0008)*(-r-1.5)) := by
      rw [SparsePairs.lStar_rpow p hp,← Real.rpow_mul hp.le]
      rw [show 2 + 1.72*r - 0.7525 + (alpha+0.0008)*(-r-1.5) =
        (1.72*r)+(2-0.7525)+(alpha+0.0008)*(-r-1.5) by ring,Real.rpow_add hp,Real.rpow_add hp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp₁ tail_exponent_small) (by positivity)


end KAM.III.Sharp
