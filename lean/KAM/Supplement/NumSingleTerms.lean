import KAM.Supplement.NumScalar

noncomputable section
namespace KAM.Supplement

open KAM.III.Profile
open scoped ComplexConjugate

def modeSlopeRow (z : ℝ) : ℕ → ℝ
  | 0 => -besselJ 1 z
  | n+1 => (besselJ n z-besselJ (n+2) z)/2

theorem modeSlopeRow_zero (z : ℝ) : modeSlopeRow z 0 = -besselJ 1 z := rfl
theorem modeSlopeRow_succ (z : ℝ) (n : ℕ) :
    modeSlopeRow z (n+1) = (besselJ n z-besselJ (n+2) z)/2 := rfl

theorem modeHarmonicTerm_value (j : ℤ) (z : ℝ) :
    harmonicScoreTerm 0 j z = w j*besselJ (j-1).natAbs z := by
  rw [harmonicScoreTerm,modeHarmonic_zero,← mul_assoc,mul_comm (conj _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  simp [norm_pow]

theorem modeHarmonicTerm_slope (j : ℤ) (z : ℝ) :
    harmonicScoreTerm 1 j z = w j*modeSlopeRow z (j-1).natAbs := by
  have h (k : ℤ) :
      (conj (Complex.I^k.natAbs)*harmonicDerivative 1 k z).re = modeSlopeRow z k.natAbs := by
    have hn : ∀ n : ℕ,
        (conj (Complex.I^n)*harmonicDerivative 1 n z).re = modeSlopeRow z n := by
      intro n
      cases n with
      | zero => simp [modeSlopeRow_zero,modeJ0'_complex]
      | succ n =>
        have h₀ : (((n+1:ℕ):ℤ)-1).natAbs = n := by omega
        have h₂ : (((n+1:ℕ):ℤ)+1).natAbs = n+2 := by omega
        have he : harmonicDerivative 1 (n+1:ℕ) z =
            Complex.I^(n+1)*((modeSlopeRow z (n+1):ℝ):ℂ) := by
          rw [modeHarmonic_step 0 _ z,modeHarmonic_zero,modeHarmonic_zero,h₀,h₂]
          rw [modeSlopeRow_succ]
          push_cast
          rw [pow_succ Complex.I (n+1),pow_succ Complex.I n, mul_assoc (Complex.I^n) Complex.I Complex.I,
            ← pow_two,Complex.I_sq]
          ring
        rw [he,← mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
        simp [norm_pow]
    rcases le_total 0 k with hk|hk
    · have e : (k.natAbs:ℤ) = k := by omega
      nth_rw 2 [← e]
      exact hn _
    · have e : -((k.natAbs:ℕ):ℤ) = k := by omega
      nth_rw 2 [← e]
      rw [modeHarmonic_even]
      exact hn _
  unfold harmonicScoreTerm
  rw [h]

theorem modeSlopeRow_tail {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1.5) (H n : ℕ)
    (hn : H < n) : |modeSlopeRow z n| ≤ (z/2)^H/H.factorial := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hanti := modeBesselEnvelope_mono hz (hz'.trans (by norm_num))
  obtain ⟨ha₀,ha₁⟩ := modeBessel_head hz hz' m
  obtain ⟨hb₀,hb₁⟩ := modeBessel_head hz hz' (m+2)
  have ha := ha₁.trans (hanti (by omega : H ≤ m))
  have hb := hb₁.trans (hanti (by omega : H ≤ m+2))
  change |(besselJ m z-besselJ (m+2) z)/2| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [ha,hb,ha₀,hb₀]

theorem modeBessel_head_one {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (n : ℕ) :
    besselJ n z ≤ 1 := by
  rw [← bessel_positive_norm hz hz']
  exact coeff_bound (fun x => (phaseExp_norm (cosinePhase z) x).le) _

end KAM.Supplement
