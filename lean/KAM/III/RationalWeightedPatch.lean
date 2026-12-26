import KAM.III.RationalSharedMesh
import KAM.III.RationalWeightedKernel

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip MeasureTheory Set

theorem rational_kernel_weighted_on_patch {U : ℕ} (I : Cells.Arc U)
    (hU : 0 < (U:ℝ)) (a F : ℝ → ℝ) (v Jt Jd : Seq)
    (L : ℝ) (ν : ℕ) (n : ℤ) (s : ℝ) (M : ℝ → ℂ)
    {l r : ℝ} (hlr : l ≤ r) :
    let a₀ := max l ((U:ℝ)*I.lo s)
    let b₀ := max a₀ (min r ((U:ℝ)*I.hi s))
    let τ := (ν:ℝ)/U
    let φ := fastPurePhase F (Flow.liftJet v 0) L U τ ((n:ℝ)/U) s
    let g (z : ℝ) := physicalCorrection Jt L U (z/U) τ s n+
      physicalCorrection Jd L U (z/U) τ s n
    ‖∫ z in l..r, M z*rationalNearKernel I a F v Jt Jd L ν n s z‖ =
      ‖∫ z in a₀..b₀,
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
  rw [intervalIntegral.integral_congr (fun z _ => hEqual z),rational_scaled_clip_sub I s hU K hlr,
    norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hU,div_eq_mul_inv,mul_comm]

end KAM.III
