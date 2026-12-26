import KAM.III.RationalFinePatchPhysical
import KAM.III.RationalFinePatchHit

noncomputable section
namespace KAM.III
open KAM.I.Strip Set MeasureTheory

theorem rational_fine_actual_patch_error {u v Jd : Seq} {P C : ℝ} {U ν : ℕ}
    (J : Flow.EndpointJets u v U P C) (I : Cells.Arc U) (n : ℤ)
    (k : Ledger.Point) (hk : Ledger.Domain k)
    {a : ℝ → ℝ} {A' : ℝ → ℂ}
    {L s l r M K V J₅ : ℝ}
    (hP : 1 ≤ P) (hU : 0 < (U:ℝ)) (hν : 0 < ν) (hL : 0 < L)
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hV : 0 ≤ V) (hJ : 0 ≤ J₅) (hlr : l ≤ r)
    (hΛ : P^k.loExp/(2*M) ≤ ‖mode 1‖*(L*(ν:ℝ)/U^2))
    (hχB : ∀ t, |rationalCutoff t| ≤ 1) (hχD : ∀ t, |deriv rationalCutoff t| ≤ K)
    (hslow : ∀ x, HasDerivAt (Flow.liftJet u 0) (Flow.slopeJet u 0 x) x)
    (hData :
      let a₀ := max l ((U:ℝ)*I.lo s)
      let b₀ := max a₀ (min r ((U:ℝ)*I.hi s))
      let g (z : ℝ) := physicalCorrection (0:Seq) L U (z/U) ((ν:ℝ)/U) s n+
        physicalCorrection Jd L U (z/U) ((ν:ℝ)/U) s n
      let A := rationalAmplitude (rationalWeightProduct a ((U:ℝ)*s)) g
      (b₀-a₀)*((1+J₅)*P^(k.grid/100000)) ≤ 1 ∧
      (∀ x, HasDerivAt A (A' x) x) ∧ Continuous A' ∧ (∀ x, ‖A x‖ ≤ 1) ∧
      (∫ x in a₀..b₀, ‖A' x‖) ≤ V ∧
      ∀ x ∈ Icc a₀ b₀,
        |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U) s 5 x| ≤
          J₅*P^(k.lam/100000)) :
    ‖∫ x in l..r, rationalFineDifference I a u v Jd L ν n s (P^(-(0.27:ℝ))) (P^(-k.betaExp)) x‖ ≤
      (8*M*(rationalIBPCost 1 K+V))*P^(k.betaExp-k.loExp)/(U:ℝ) := by
  let a₀ := max l ((U:ℝ)*I.lo s)
  let b₀ := max a₀ (min r ((U:ℝ)*I.hi s))
  have hab : a₀ ≤ b₀ := le_max_left ..
  unfold rationalFineDifference
  rw [rational_kernel_weighted_on_patch I hU a (Flow.liftJet u 0) v 0 Jd L ν n s _ hlr]
  apply div_le_div_of_nonneg_right _ hU.le
  have H := rational_fine_patch_physical J k hk (X:=(n:ℝ)/U) (ν:=(ν:ℝ)) (τ:=(ν:ℝ)/U)
    (s:=s) hP hU (Nat.cast_pos.mpr hν) hL hM hK hV hJ hab hData.1 hΛ
    hχB hχD hslow hData.2.1 hData.2.2.1 (fun x _ => hData.2.2.2.1 x)
    hData.2.2.2.2.1 hData.2.2.2.2.2
  simpa only [rationalSlopeMask,Complex.ofReal_sub,signedWave,KAM.II.Packet.waveR] using H

end KAM.III
