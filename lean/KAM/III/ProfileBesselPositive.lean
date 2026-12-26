import KAM.III.ProfileBesselFourier
import Mathlib.Analysis.SpecificLimits.Normed

/-! Positivity of the integer-order Bessel coefficients in the small-budget range. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip

theorem besselTerm_nonneg {z : ℝ} (hz : 0 ≤ z) (n j : ℕ) : 0 ≤ besselTerm n j z := by
  unfold besselTerm
  positivity

theorem besselTerm_summable {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (n : ℕ) :
    Summable (fun j => besselTerm n j z) := by
  have hq : 0 ≤ ((z/2:ℝ)^2) := sq_nonneg _
  have hq' : ((z/2:ℝ)^2) < 1 := by
    have h := pow_le_pow_left₀ (show 0 ≤ z/2 by positivity) (show z/2 ≤ 1/2 by linarith) 2
    linarith
  have hs := (summable_geometric_of_lt_one hq hq').mul_left ((z/2)^n)
  apply hs.of_nonneg_of_le (besselTerm_nonneg hz n)
  intro j
  have hden : (1:ℝ) ≤ (j.factorial:ℝ)*((n+j).factorial:ℝ) := by
    have h₁ : (1:ℝ) ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h₂ : (1:ℝ) ≤ ((n+j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+j)
    exact one_le_mul_of_one_le_of_one_le h₁ h₂
  unfold besselTerm
  rw [Nat.cast_mul,pow_add,pow_mul]
  exact div_le_self (by positivity) hden

theorem besselTerm_antitone {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (n : ℕ) :
    Antitone (fun j => besselTerm n j z) := by
  apply antitone_nat_of_succ_le
  intro j
  have hz₂ : (z/2)^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (show 0 ≤ z/2 by positivity) (show z/2 ≤ 1/2 by linarith) 2
    linarith
  have hf : ((j.factorial*(n+j).factorial:ℕ):ℝ) ≤
      (((j+1).factorial*(n+(j+1)).factorial:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_le_mul
      (Nat.factorial_le (by omega : j ≤ j+1))
      (Nat.factorial_le (by omega : n+j ≤ n+(j+1)))
  unfold besselTerm
  rw [show n+2*(j+1)=n+2*j+2 by omega,pow_add]
  have hh : (z/2)^(n+2*j)*(z/2)^2 ≤ (z/2)^(n+2*j) :=
    mul_le_of_le_one_right (by positivity) hz₂
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hf)

theorem besselJ_nonneg {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (n : ℕ) :
    0 ≤ besselJ n z := by
  have h := (besselTerm_antitone hz hz' n).alternating_series_le_tendsto
    (besselTerm_summable hz hz' n).tendsto_alternating_series_tsum 1
  have h₀ := (besselTerm_antitone hz hz' n) (show 0 ≤ (1:ℕ) by omega)
  change _ ≤ besselJ n z at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h,h₀]

theorem bessel_positive_norm {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (n : ℕ) :
    ‖unitCoeff (phaseExp (cosinePhase z)) n‖ = besselJ n z := by
  rw [cosine_bessel_positive,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (besselJ_nonneg hz hz' n)]

theorem bessel_norm {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (j : ℤ) :
    ‖unitCoeff (phaseExp (cosinePhase z)) j‖ = besselJ j.natAbs z := by
  by_cases hj : 0 ≤ j
  · have h : (j.natAbs:ℤ) = j := by omega
    nth_rw 1 [← h]
    exact bessel_positive_norm hz hz' j.natAbs
  · have h : -((j.natAbs:ℕ):ℤ) = j := by omega
    nth_rw 1 [← h,cosineExp_fourier_even]
    exact bessel_positive_norm hz hz' j.natAbs

theorem cosine_score_bessel {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    B 1 (cosinePhase z) = ∑' j : ℤ, w j*besselJ (j-1).natAbs z := by
  unfold B
  simp_rw [bessel_norm hz hz']

end KAM.III.Profile
