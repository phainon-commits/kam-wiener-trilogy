import KAM.III.RationalWeightedPatch
import KAM.III.RationalFinalSupport
import KAM.III.RationalFinePatchCost

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip Set MeasureTheory

def rationalFineDifference {U : ℕ} (I : Cells.Arc U) (a : ℝ → ℝ) (u v Jd : Seq)
    (L : ℝ) (ν : ℕ) (n : ℤ) (s η₀ η₁ z : ℝ) : ℂ :=
  (rationalSlopeMask u v U ν n s η₀ rationalCutoff z-
    rationalSlopeMask u v U ν n s η₁ rationalCutoff z) *
    rationalNearKernel I a (Flow.liftJet u 0) v 0 Jd L ν n s z

theorem rational_fine_patch_hit {U ν : ℕ} (I : Cells.Arc U) {a : ℝ → ℝ} {u v Jd : Seq}
    {L s η₀ η₁ l r : ℝ} {n : ℤ} (hη : 0 < η₁) (hη' : η₁ ≤ η₀) (hlr : l ≤ r)
    (h : (∫ z in l..r, rationalFineDifference I a u v Jd L ν n s η₀ η₁ z) ≠ 0) :
    ∃ z∈Icc l r, z/(U:ℝ) ∈ I.overlap s ∧
      |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U) s 0 z| ≤ 2*η₀ := by
  let D := fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U) s 0
  by_contra! hOut
  apply h
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hlr] at hz
  by_cases hz' : z/(U:ℝ)∈I.overlap s
  · have H (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ η₀) :
        rationalCutoff (D z/η)=0 := by
      apply rationalCutoff_zero
      rw [abs_div,abs_of_pos hη₀,le_div_iff₀ hη₀]
      linarith only [hOut z hz hz',hη₁]
    have H₁ := H η₁ hη hη'
    have H₀ := H η₀ (hη.trans_le hη') le_rfl
    change rationalFineDifference I a u v Jd L ν n s η₀ η₁ z=0
    simp only [rationalFineDifference,rationalSlopeMask,show D z=fastSlopeJet
      (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U) s 0 z from rfl] at H₀ H₁ ⊢
    simp [H₀,H₁]
  · simp [rationalFineDifference,rationalNearKernel,hz']

end KAM.III
