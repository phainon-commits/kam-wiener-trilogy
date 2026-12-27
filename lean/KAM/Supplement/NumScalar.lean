import KAM.Supplement.NumConcavity

/-! Rational enclosures of the retained Bessel coefficients. -/
noncomputable section
namespace KAM.Supplement

open KAM.III.Profile KAM.III.Profile.Certificate

def modeBesselRat (N n : ℕ) (z : ℚ) : ℚ :=
  modeTally N (fun j => (-1:ℚ)^j*(z/2)^(n+2*j)/(j.factorial*(n+j).factorial:ℕ))

theorem modeBesselRat_cast (N n : ℕ) (z : ℚ) :
    (modeBesselRat N n z:ℝ) = modeBesselPartial N n (z:ℝ) := by
  unfold modeBesselRat modeBesselPartial
  rw [modeTally_eq,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold besselTerm
  push_cast
  ring

def modeBesselLow (z : ℚ) (n : ℕ) : ℚ := roundDown (modeBesselRat 12 n z)
def modeBesselHigh (z : ℚ) (n : ℕ) : ℚ := roundUp (modeBesselRat 13 n z)

theorem modeBesselRounded {z : ℚ} (hz : 0 ≤ (z:ℝ)) (hz' : (z:ℝ) ≤ 1.5) (n : ℕ) :
    (modeBesselLow z n:ℝ) ≤ besselJ n z ∧ besselJ n z ≤ (modeBesselHigh z n:ℝ) := by
  have h := modeBessel_bounds hz hz' n 6
  exact ⟨(Rat.cast_le.mpr (roundDown_le _)).trans ((modeBesselRat_cast 12 n z).symm ▸ h.1),
    ((modeBesselRat_cast 13 n z).symm ▸ h.2).trans (Rat.cast_le.mpr (le_roundUp _))⟩

theorem modeWeightLower_nonneg (j : ℤ) : 0 ≤ weightLower j := by
  unfold weightLower roundDown
  have h : (0:ℚ) ≤ ((outerDistance j)^2)⁻¹ * (grid:ℚ) := by positivity
  exact div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr h) (by positivity)

theorem modeFiniteError {ι : Type*} {a b : ι → ℝ} (ha : Summable a) (hb : Summable b)
    {E : ℝ} {c : ι → ℝ} (hc : Summable c)
    (h : ∀ j, |a j-b j| ≤ c j*E) :
    |(∑' j, a j)-(∑' j, b j)| ≤ (∑' j, c j)*E := by
  have hs := (ha.sub hb).norm
  calc
    _ = ‖∑' j, (a j-b j)‖ := by rw [Summable.tsum_sub ha hb,Real.norm_eq_abs]
    _ ≤ ∑' j, ‖a j-b j‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j, c j*E := hs.tsum_le_tsum (fun j => by simpa only [Real.norm_eq_abs] using h j)
      (hc.mul_right E)
    _ = _ := tsum_mul_right

end KAM.Supplement
