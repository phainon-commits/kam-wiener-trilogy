import KAM.III.RationalScaledClip
import KAM.III.RationalProductAmplitude

noncomputable section
namespace KAM.III
open Classical
open KAM.I.Strip MeasureTheory Set

theorem rational_kernel_weighted_exact {U : ℕ} (I : Cells.Arc U)
    (hU : 0 < (U:ℝ)) (a F : ℝ → ℝ) (v Jt Jd : Seq)
    (L : ℝ) (ν : ℕ) (n : ℤ) (s : ℝ) (M : ℝ → ℂ) :
    let τ := (ν:ℝ)/U
    let φ := fastPurePhase F (Flow.liftJet v 0) L U τ ((n:ℝ)/U) s
    let g (z : ℝ) := physicalCorrection Jt L U (z/U) τ s n+
      physicalCorrection Jd L U (z/U) τ s n
    ‖∫ z in (0:ℝ)..1, M z*rationalNearKernel I a F v Jt Jd L ν n s z‖ =
      ‖∫ z in (U:ℝ)*I.lo s..(U:ℝ)*I.hi s,
        M z*rationalAmplitude (rationalWeightProduct a ((U:ℝ)*s)) g z * signedWave (φ z)‖/(U:ℝ) := by
  let τ := (ν:ℝ)/U
  let φ := fastPurePhase F (Flow.liftJet v 0) L U τ ((n:ℝ)/U) s
  let g (z : ℝ) := physicalCorrection Jt L U (z/U) τ s n+physicalCorrection Jd L U (z/U) τ s n
  let K := fun z => M z*rationalAmplitude (rationalWeightProduct a ((U:ℝ)*s)) g z * signedWave (φ z)
  dsimp only
  have hEqual (z : ℝ) :
      M z*rationalNearKernel I a F v Jt Jd L ν n s z=
        if z/(U:ℝ)∈I.overlap s then ((U:ℝ):ℂ)⁻¹*K z else 0 := by
    by_cases hz : z/(U:ℝ)∈I.overlap s
    · simp only [rationalNearKernel,if_pos hz,K,rationalAmplitude,rationalWeightProduct,Complex.ofReal_mul]
      have hWave : signedWave (φ z+physicalCorrection Jt L U (z/U) τ s n+
          physicalCorrection Jd L U (z/U) τ s n) =
          KAM.II.Packet.waveR (g z)*signedWave (φ z) := by
        change signedWave (φ z+physicalCorrection Jt L U (z/U) τ s n+
          physicalCorrection Jd L U (z/U) τ s n)=signedWave (g z)*signedWave (φ z)
        rw [← signedWave_add]
        congr 1
        unfold g
        ring
      change M z*(((U:ℝ):ℂ)⁻¹*((a (z+(U:ℝ)*s):ℂ)*a z*
        signedWave (φ z+physicalCorrection Jt L U (z/U) τ s n+
          physicalCorrection Jd L U (z/U) τ s n))) = _
      rw [hWave]
      ring
    · simp [rationalNearKernel,hz]
  exact (congrArg norm (intervalIntegral.integral_congr (fun z _ => hEqual z))).trans
    (rational_scaled_clip_norm I s hU K)

end KAM.III
