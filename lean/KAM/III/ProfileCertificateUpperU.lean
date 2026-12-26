import KAM.III.ProfileCertificateWeightSums
import KAM.III.ProfileCertificateInterval

/-! Rational upper evaluation of the weighted reference energy. -/
noncomputable section
namespace KAM.III.Profile.Certificate

def weightedUpperAt (N : ℕ) : ℚ :=
  squareUpperAt N+
    2*tally 12 (fun n => p (n+1)*(2*massUpperAt N/(n+1:ℕ)^2-2*lowerCrossAt (n+1)))

theorem weightedUpper_sound {N : ℕ} (hN : 0 < N) :
    weightedEnergy referenceSeq ≤ (weightedUpperAt N:ℝ) := by
  have h := weightedEnergy_of_weight_sums (mass_upper_sound hN) (square_upper_sound hN)
    (fun n => (lowerCrossAt n:ℝ)) (fun n _ => cross_lower_sound (n+1))
  unfold weightedUpperAt
  rw [tally_eq]
  push_cast
  simpa only [Nat.cast_add,Nat.cast_one] using h



end KAM.III.Profile.Certificate

