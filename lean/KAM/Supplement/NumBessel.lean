import KAM.Supplement.VarOne
import KAM.III.ProfileBesselConcavity

/-! Alternating bounds on Bessel coefficients up to the first amplitude exclusion point. -/
noncomputable section
namespace KAM.Supplement

open KAM.III.Profile

theorem modeBesselTerm_summable {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1.5) (n : ℕ) :
    Summable (fun j => besselTerm n j z) := by
  have hq : 0 ≤ ((z/2:ℝ)^2) := sq_nonneg _
  have hq' : ((z/2:ℝ)^2) < 1 := by
    have h := pow_le_pow_left₀ (show 0 ≤ z/2 by positivity) (show z/2 ≤ 3/4 by linarith) 2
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

theorem modeBesselTerm_antitone {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1.5) (n : ℕ) :
    Antitone (fun j => besselTerm n j z) := by
  apply antitone_nat_of_succ_le
  intro j
  have hz₂ : (z/2)^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (show 0 ≤ z/2 by positivity) (show z/2 ≤ 3/4 by linarith) 2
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

def modeBesselPartial (N n : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (-1:ℝ)^j*besselTerm n j z

theorem modeBessel_bounds {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1.5) (n m : ℕ) :
    modeBesselPartial (2*m) n z ≤ besselJ n z ∧
      besselJ n z ≤ modeBesselPartial (2*m+1) n z := by
  have h := (modeBesselTerm_summable hz hz' n).tendsto_alternating_series_tsum
  have ha := modeBesselTerm_antitone hz hz' n
  exact ⟨ha.alternating_series_le_tendsto h m,ha.tendsto_le_alternating_series h m⟩

theorem modeBessel_head {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1.5) (n : ℕ) :
    0 ≤ besselJ n z ∧ besselJ n z ≤ (z/2)^n/n.factorial := by
  have hl := (modeBessel_bounds hz hz' n 1).1
  have hu := (modeBessel_bounds hz hz' n 0).2
  have ha := (modeBesselTerm_antitone hz hz' n) (show 0 ≤ (1:ℕ) by omega)
  norm_num [modeBesselPartial,Finset.sum_range_succ] at hl
  norm_num [modeBesselPartial,besselTerm,Finset.sum_range_succ] at hu
  exact ⟨by linarith only [hl,ha],hu⟩

theorem modeBesselEnvelope_mono {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2) :
    Antitone (fun n : ℕ => (z/2)^n/n.factorial) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [pow_succ]
  have hz₀ : 0 ≤ z/2 := by positivity
  have hz₁ : z/2 ≤ 1 := by linarith
  have hf : (n.factorial:ℝ) ≤ ((n+1).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le (show n ≤ n+1 by omega)
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hz₀ _) hz₁)
    (by positivity)).trans (div_le_div_of_nonneg_left (pow_nonneg hz₀ _) (by positivity) hf)

end KAM.Supplement
