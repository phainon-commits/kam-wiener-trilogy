import KAM.III.RationalPhysicalPhase
import KAM.III.SignedFinePhysical
import KAM.III.RationalSlopeJet

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip

theorem physicalFine_mask_exact (u v : Strip.Seq) (χ : ℝ → ℝ)
    {P U ν τ s X z μ β : ℝ} (hν : ν=P^μ) :
    let t := z/U
    let x := X+Flow.liftJet v 0 t
    let δ := τ+Flow.liftJet v 0 (t+s)-Flow.liftJet v 0 t
    let ψ₁ := Flow.liftJet v 1 t
    let ψ₂ := Flow.liftJet v 1 (t+s)
    physicalMask χ u P U μ β δ ψ₁ ψ₂ 1 x =
      χ (fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s 0 z/P^(-β)) := by
  dsimp only
  unfold physicalMask
  rw [fastSlopeJet_zero]
  unfold fastSlope
  rw [hν,one_mul]
  congr 2
  have H :
      X+Flow.liftJet v 0 (z/U)+(τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U)) =
      X+τ+Flow.liftJet v 0 (z/U+s) := by ring
  rw [H]
  rfl

theorem physicalFine_phase_exact (u v B : Strip.Seq) (χ : ℝ → ℝ)
    {P U ν τ s z L μ β : ℝ} (hν : ν=P^μ) (n : ℤ) :
    let t := z/U
    let X := (n:ℝ)/U
    let x := X+Flow.liftJet v 0 t
    let δ := τ+Flow.liftJet v 0 (t+s)-Flow.liftJet v 0 t
    let ψ₁ := Flow.liftJet v 1 t
    let ψ₂ := Flow.liftJet v 1 (t+s)
    let A := physicalMask χ u P U μ β δ ψ₁ ψ₂ 1 x
    (A:ℂ)*signedWave
      (signedPhase L δ (Flow.liftJet u 0) (Flow.liftJet u 0) x+physicalCorrection B L U t τ s n) =
    (χ (fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s 0 z/P^(-β)):ℂ)*
      signedWave (fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U τ X s z
        +physicalCorrection B L U t τ s n) := by
  dsimp only
  rw [physicalFine_mask_exact u v χ hν,fastPurePhase_exact]

end KAM.III
