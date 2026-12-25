import KAM.I.CoeffExpansion
import KAM.I.CoeffTailSup
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace KAM.I.Coeff

/-- Positive coefficients of the real two-cosine test, after degrees are
tracked separately at the high and low input modes. -/
noncomputable def positiveCosineWeights (p b : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then 1/2 else if k = p then ((p+b : ℕ) : ℝ)^(-r)/2 else 0

theorem positiveCosineWeights_nonneg (p b : ℕ) (r : ℝ) (k : ℕ) :
    0 ≤ positiveCosineWeights p b r k := by
  unfold positiveCosineWeights
  split <;> positivity

/-- A concrete row normalized by the target A^s weight. Derivatives are
rescaled by 2π, as in the tree weights. Their common degree permits restoring
the factor (2π)^b at the end of the analytic specialization. -/
theorem cosine_star_output_lower (z : ℂ) (p b : ℕ) (r s : ℝ)
    (hp : 1 < p) (hb : b < p) :
    let q := p+b
    let A := fun k => (divisor z k^2)⁻¹
    let c := positiveCosineWeights p b r
    let cStar := (A 1)^b / ((2 : ℝ)^(2*b+1)*(b.factorial : ℝ))
    cStar * kernelWeight z (r-s-(b : ℝ)) q ≤
      (q : ℝ)^s * ‖∑ t ∈ Packet.positiveTerms p b, t.weight A c‖ := by
  dsimp only
  let q := p+b
  let A := fun k => (divisor z k^2)⁻¹
  have hq : 0 < (q : ℝ) := by
    exact_mod_cast (show 0 < q by dsimp [q]; omega)
  have h := Packet.positiveTreeSum_output_bound A (positiveCosineWeights p b r)
    p b (by omega) hb (fun k => inv_nonneg.mpr (sq_nonneg _))
    (positiveCosineWeights_nonneg p b r)
  have hp1 : p ≠ 1 := by omega
  have hcp : positiveCosineWeights p b r p = (q:ℝ)^(-r)/2 := by
    simp [positiveCosineWeights, hp1, q]
  have hc1 : positiveCosineWeights p b r 1 = (2:ℝ)⁻¹ := by
    simp [positiveCosineWeights]
  rw [hcp, hc1] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hq.le _))
  change (A 1)^b / ((2 : ℝ)^(2*b+1)*(b.factorial : ℝ)) *
      kernelWeight z (r-s-(b : ℝ)) q ≤
      (q : ℝ)^s * (A q * ((q : ℝ)^(-r)/2) * ((q : ℝ)/2)^b /
        (b.factorial : ℝ) * (A 1*(2:ℝ)⁻¹)^b)
  apply le_of_eq
  have hr : (q : ℝ)^(-(r-s-(b : ℝ))) =
      (q : ℝ)^s * (q : ℝ)^(-r) * (q : ℝ)^b := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq, ← Real.rpow_add hq]
    congr 1
    ring
  have htwo : (2 : ℝ)^(2*b+1) = (2:ℝ)^b * (2:ℝ)^b * 2 := by
    rw [pow_succ, two_mul, pow_add]
  rw [kernelWeight, hr, htwo]
  unfold A
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow]
  ring

end KAM.I.Coeff
