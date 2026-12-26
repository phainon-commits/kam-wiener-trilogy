import KAM.III.RationalNearGeometry
import KAM.III.LedgerRationalInsertion
import KAM.III.RationalAmplitude

noncomputable section
namespace KAM.III
open Set KAM.I KAM.I.Strip MeasureTheory intervalIntegral

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem global_cutoff_arc {χ χ' : ℝ → ℝ} {A A' : ℝ → ℂ}
    {β L ν τ X s M K a b μ w N : ℝ} (hP : 1 ≤ P) (hU : 0 < U)
    (hU₀ : P^(0.5:ℝ) ≤ 2*U) (hU₁ : U ≤ P^(0.5:ℝ)) (hU' : P^(0.4950501:ℝ) ≤ U)
    (hL : 0 < L) (hν : ν=P^μ) (hτ : τ=ν/U) (hμ : 0 ≤ μ) (hμ' : μ ≤ 0.156)
    (hw : 0 ≤ w) (hN : 0 ≤ N) (hLarge : 4*N ≤ P^(0.437:ℝ))
    (hs : U*|s| ≤ N*P^(-0.437+μ-w)) (hab : a ≤ b) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχc : Continuous χ')
    (hχB : ∀ t, |χ t| ≤ 1) (hχD : ∀ t, |χ' t| ≤ K)
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    (hslow : ∀ x, HasDerivAt (Flow.liftJet u 0) (Flow.slopeJet u 0 x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x) (hAc : Continuous A')
    (hB : ∀ x ∈ Icc a b, ‖A x‖ ≤ M) :
    let D := fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s
    let φ := fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U τ X s
    let C₅ := rationalJetCost C*(2+N)
    let F := (1+C₅)*P^((0.059+β)/5)
    ‖∫ x in a..b, ((1-χ (D 0 x/P^(-β)):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)‖ ≤
      (((b-a)*F+1)*rationalIBPCost M K+2*(∫ x in a..b, ‖A' x‖))/(P^(-β)*(‖mode 1‖*(L*ν/U^2))) := by
  let C₅ := rationalJetCost C*(2+N)
  let F := (1+C₅)*P^((0.059+β)/5)
  have hC₅ : 0 ≤ C₅ := mul_nonneg (rationalJetCost_nonneg (zero_le_one.trans J.positive)) (by positivity)
  have hν₀ : 0 < ν := by rw [hν]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hD (x : ℝ) :
      |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s 5 x| ≤ C₅*P^(0.059:ℝ) := by
    let δ := τ+Flow.liftJet v 0 (x/U+s)-Flow.liftJet v 0 (x/U)
    have hg := (J.near_fine_geometry hP hU hU₀ hU₁ (z := x) hν hτ hμ hμ' hw hN hLarge hs).1
    exact J.global_fast_slope_jets hP hU' hν₀ hν (δ := δ) rfl hg.shift_pos.le
      (by rw [hν]; exact hg.du) hN hw hs 5 le_rfl
  have hWidth : C₅*P^(0.059:ℝ)/F^5 ≤ P^(-β) :=
    rational_cutoff_width_scale hP hC₅ (by linarith) (by linarith)
  exact J.cutoff_uniform_endpoint (by positivity) hU hL hν₀ hF hab hM hK
    (by positivity) hχ hχc hχB hχD hOne hZero hslow hA hAc hB (fun x _ => hD x) hWidth

end Flow.EndpointJets
end KAM.III
