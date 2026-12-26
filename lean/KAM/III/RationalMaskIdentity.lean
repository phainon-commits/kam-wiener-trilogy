import KAM.III.RationalShiftDominance
import KAM.III.RationalChordComparison
import KAM.III.FlowJetEndpoints

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set

theorem chordExp_abs_lower {δ b : ℝ} (hδ : 0 < δ) (hB : |δ*b| ≤ 1) :
    Real.exp (-1)* |b| ≤ |chordExp δ b| := by
  have h₀ : chordExp δ 0=0 := by simp [chordExp]
  rcases le_or_gt 0 b with h|h
  · have H := (chordExp_secant hδ h (by norm_num) (abs_le.mp hB).2).1
    rw [sub_zero,h₀,sub_zero] at H
    rw [abs_of_nonneg h]
    exact H.trans (le_abs_self _)
  · have H := (chordExp_secant hδ h.le (abs_le.mp hB).1 (by norm_num)).1
    rw [h₀,zero_sub,zero_sub] at H
    rw [abs_of_nonpos h.le]
    exact H.trans (neg_le_abs _)

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem log_slope_deriv (x : ℝ) : HasDerivAt (logSlope u) (logCurvature u x) x := by
  have hA : 0 < Flow.slopeJet u 0 x := (show (0:ℝ)<1/2 by norm_num).trans_le (J.slope x).1
  unfold logSlope logCurvature
  simpa only [Nat.zero_add,Flow.slope_jet_zero,Flow.slope_jet_one] using (J.dA 0 x).log hA.ne'

theorem fast_slope_mask_exact {ν τ X s z δ x ψ₁ ψ₂ : ℝ}
    (hδ : 0 < δ) (hx : x=X+Flow.liftJet v 0 (z/U))
    (hδ' : δ=τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U))
    (hψ₁ : ψ₁=Flow.liftJet v 1 (z/U)) (hψ₂ : ψ₂=Flow.liftJet v 1 (z/U+s)) :
    let B := -(Real.log ψ₂-Real.log ψ₁)/δ
    fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s 0 z =
      ((U*δ/ν)*ψ₁)*physicalSlope u x*chordExp δ (chordLog u δ x-B) := by
  let B := -(Real.log ψ₂-Real.log ψ₁)/δ
  have h₁ : 0 < ψ₁ := by rw [hψ₁]; exact (show (0:ℝ)<1/2 by norm_num).trans_le (J.psi _).1
  have h₂ : 0 < ψ₂ := by rw [hψ₂]; exact (show (0:ℝ)<1/2 by norm_num).trans_le (J.psi _).1
  have hA (y : ℝ) : 0 < physicalSlope u y :=
    (show (0:ℝ)<1/2 by norm_num).trans_le (J.slope y).1
  have H := signed_chord_exact (mul_pos (hA x) h₁) (mul_pos (hA (x+δ)) h₂) hδ.ne'
  rw [Real.log_mul (hA (x+δ)).ne' h₂.ne',Real.log_mul (hA x).ne' h₁.ne'] at H
  have hT :
      (Real.log (physicalSlope u (x+δ))+Real.log ψ₂-(Real.log (physicalSlope u x)+Real.log ψ₁))/δ =
      chordLog u δ x-B := by unfold chordLog logSlope B; ring
  rw [hT] at H
  change _ = ((U*δ/ν)*ψ₁)*physicalSlope u x*chordExp δ (chordLog u δ x-B)
  rw [fastSlopeJet_zero]
  unfold fastSlope
  rw [← hx,← hψ₁,← hψ₂,Flow.slope_jet_zero]
  rw [show X+τ+Flow.liftJet v 0 (z/U+s)=x+δ by rw [hx,hδ']; ring,H]
  ring

theorem fast_slope_small_chord {ν τ X s z δ x ψ₁ ψ₂ E : ℝ}
    (hδ : 0 < δ) (hx : x=X+Flow.liftJet v 0 (z/U))
    (hδ' : δ=τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U))
    (hψ₁ : ψ₁=Flow.liftJet v 1 (z/U)) (hψ₂ : ψ₂=Flow.liftJet v 1 (z/U+s))
    (hd : 1/2 ≤ U*δ/ν)
    (hB : let B := -(Real.log ψ₂-Real.log ψ₁)/δ; |δ*(chordLog u δ x-B)| ≤ 1)
    (hD : |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s 0 z| ≤ E) :
    let B := -(Real.log ψ₂-Real.log ψ₁)/δ
    |chordLog u δ x-B| ≤ 8*Real.exp 1*E := by
  let B := -(Real.log ψ₂-Real.log ψ₁)/δ
  let t := chordLog u δ x-B
  let c := (U*δ/ν)*ψ₁*physicalSlope u x
  have hA : 1/2 ≤ physicalSlope u x := (J.slope x).1
  have hψ : 1/2 ≤ ψ₁ := by rw [hψ₁]; exact (J.psi _).1
  have hc : 1/8 ≤ c := by
    have H := mul_le_mul (mul_le_mul hd hψ (by norm_num) (by linarith)) hA
      (by norm_num) (by positivity : 0 ≤ (U*δ/ν)*ψ₁)
    norm_num at H
    exact H
  have hD' : c* |chordExp δ t| ≤ E := by
    have H := J.fast_slope_mask_exact (ν := ν) hδ hx hδ' hψ₁ hψ₂
    change _=c*chordExp δ t at H
    rwa [H,abs_mul,abs_of_nonneg (by linarith : 0 ≤ c)] at hD
  have h₁ := chordExp_abs_lower hδ hB
  have h₂ := (mul_le_mul hc h₁ (by positivity) (by linarith : 0 ≤ c)).trans hD'
  change |t| ≤ _
  have H : E/((1/8:ℝ)*Real.exp (-1))=8*Real.exp 1*E := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos 1).ne']
  rw [← H]
  exact (le_div_iff₀ (by positivity : 0 < (1/8:ℝ)*Real.exp (-1))).2 (by linarith only [h₂])

end Flow.EndpointJets
end KAM.III
