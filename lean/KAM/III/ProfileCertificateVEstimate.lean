import KAM.III.ProfileCertificateVResidual
import KAM.III.ProfileCertificateInterval

/-! Rational value of the truncated reciprocal series and its Wiener error. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip

def rationalDeviation : ℚ := 462335454888/10^12

def rationalResidualAllowance (n : ℕ) : ℚ :=
  (24*(n+1:ℕ)+1:ℕ)/(2*(grid:ℚ))

def rationalPowerError : ℕ → ℚ
  | 0 => 0
  | n+1 => rationalDeviation*rationalPowerError n+rationalResidualAllowance n

def rationalCenter (rows : ℕ → List ℤ) (n : ℕ) : ℚ := (coefficient (rows n) (12*n):ℚ)/(grid:ℚ)

def rationalVEstimate (rows : ℕ → List ℤ) : ℚ :=
  tally 45 (fun n => rationalCenter rows n+rationalPowerError n)+
    rationalDeviation^45/(1-rationalDeviation)

def rationalV : ℚ := 162931732673908487/(15625*10^13)

theorem rational_deviation_cast : (rationalDeviation:ℝ) = multiplierDeviation := by
  rw [multiplier_deviation]
  norm_num [rationalDeviation]

theorem rational_error_cast (n : ℕ) :
    (rationalPowerError n:ℝ) =
      powerError multiplierDeviation reciprocalResidualAllowance n := by
  induction n with
  | zero => simp [rationalPowerError,powerError]
  | succ n ih =>
    rw [rationalPowerError,powerError]
    push_cast
    rw [rational_deviation_cast,ih]
    simp only [rationalResidualAllowance,reciprocalResidualAllowance,Rat.cast_div,Rat.cast_mul,
      Rat.cast_natCast,Rat.cast_ofNat]

theorem rational_center_cast (rows : ℕ → List ℤ) (n : ℕ) :
    (rationalCenter rows n:ℝ) = (roundedReciprocalPower rows n 0).re := by
  unfold rationalCenter roundedReciprocalPower gridSeq
  have hi : gridIndex (-(12*(n:ℤ))) (rows n) 0 =
      coefficient (rows n) (12*n) := by
    unfold gridIndex coefficient
    have he : 0 - (-(12*(n:ℤ))) = ((12*n:ℕ):ℤ) := by push_cast; ring
    rw [if_pos (by omega : -(12*(n:ℤ)) ≤ 0),he,Int.toNat_natCast]
  rw [hi]
  push_cast
  rw [← Complex.ofReal_intCast,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]

theorem reciprocal_upperV_of_rows (rows : ℕ → List ℤ)
    (h0 : rows 0 = [10000000000000000000])
    (h : ∀ n < 44, reciprocalPairValid n (rows n) (rows (n+1)) = true)
    (hNumeric : rationalVEstimate rows ≤ rationalV) :
    multiplierReciprocalIntegral ≤ upperV := by
  have hR (n : ℕ) (hn : n+1 < 45) :
      size 0 (roundedReciprocalPower rows (n+1)-
        conv (roundedReciprocalPower rows n) reciprocalInputSeq) ≤ reciprocalResidualAllowance n :=
    roundedReciprocalPower_residual (h n (by omega))
  have hbound := rounded_reciprocal_certificate 45 (roundedReciprocalPower rows)
    (roundedReciprocalPower_mem rows) (roundedReciprocalPower_zero h0) reciprocalInput_size.le
    reciprocalResidualAllowance hR
  have hcast : (rationalVEstimate rows:ℝ) ≤ (rationalV:ℝ) := Rat.cast_le.mpr hNumeric
  have h' : (rationalV:ℝ) = upperV := by norm_num [rationalV,upperV]
  unfold rationalVEstimate at hcast
  rw [tally_eq] at hcast
  push_cast at hcast
  simp only [rational_center_cast,rational_error_cast,rational_deviation_cast,h'] at hcast
  exact hbound.trans hcast

end KAM.III.Profile.Certificate


