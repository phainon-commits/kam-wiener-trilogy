import KAM.III.RationalPhase
import KAM.III.RationalCutoffUniform
import KAM.III.LedgerRationalEndpoint

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set MeasureTheory intervalIntegral

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem pure_phase_hasDeriv_slopeJet {L ν τ X s z : ℝ} (hU : U ≠ 0) (hν : ν ≠ 0)
    (hslow : ∀ x, HasDerivAt (Flow.liftJet u 0) (Flow.slopeJet u 0 x) x) :
    HasDerivAt (fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U τ X s)
      ((L*ν/U^2)*fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s 0 z) z := by
  rw [fastSlopeJet_zero]
  exact fastPurePhase_hasDeriv hU hν hslow
    (fun x => J.dψ 0 x)

theorem cutoff_uniform_endpoint {χ χ' : ℝ → ℝ} {A A' : ℝ → ℂ}
    {η L ν τ X s M K C₅ a b F : ℝ} (hη : 0 < η) (hU : 0 < U)
    (hL : 0 < L) (hν : 0 < ν) (hF : 0 < F) (hab : a ≤ b)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C₅)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχc : Continuous χ')
    (hχB : ∀ t, |χ t| ≤ 1) (hχD : ∀ t, |χ' t| ≤ K)
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    (hslow : ∀ x, HasDerivAt (Flow.liftJet u 0) (Flow.slopeJet u 0 x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x) (hAc : Continuous A')
    (hB : ∀ x ∈ Icc a b, ‖A x‖ ≤ M)
    (hC₅ : ∀ x ∈ Icc a b,
      |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s 5 x| ≤ C₅)
    (hwidth : C₅/(F^5) ≤ η) :
    let D := fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s
    let φ := fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U τ X s
    ‖∫ x in a..b, ((1-χ (D 0 x/η):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)‖ ≤
      (((b-a)*F+1)*rationalIBPCost M K+2*(∫ x in a..b, ‖A' x‖))/(η*(‖mode 1‖*(L*ν/U^2))) := by
  exact rational_cutoff_uniform_ibp hη (by positivity) hF hab hM hK hC hχ hχc
    hχB hχD hOne hZero _ hA hAc (fun _ => J.pure_phase_hasDeriv_slopeJet hU.ne' hν.ne' hslow)
    (fun k _ x => fastSlopeJet_hasDeriv hU.ne' J.dA J.dψ k x) hB hC₅ hwidth

end Flow.EndpointJets
end KAM.III
