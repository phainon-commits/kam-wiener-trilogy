import KAM.III.RationalCurvatureLocal
import KAM.III.LedgerRationalTarget

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem rational_actual_center {ν τ s z X δ a w μ N K : ℝ} {j : ℤ}
    (hP : 1 ≤ P) (hU : 0 < U) (hU' : P^(0.5:ℝ) ≤ 2*U)
    (hν : 0 < ν) (hν' : ν=P^μ) (hτ : τ=ν/U)
    (hδ : 0 < δ) (hδ' : δ=τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U))
    (hδL : ν/(2*U) ≤ δ) (hδN : 1/2 ≤ U*δ/ν)
    (hN : 1 ≤ N) (hN₀ : 2*C+4*C^2 ≤ N) (hN₁ : 2*C ≤ N)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 0.156) (hw : 0 ≤ w) (ha : a ≤ 0.01458)
    (hs : U* |s| ≤ N*P^(-0.437+μ-w)) (hε : |δ-τ|/τ ≤ N*P^(-0.437-w))
    (hSmall : δ*(2*C*P^(0.0484:ℝ))+(2*C*P^(0.495:ℝ))* |s| ≤ 1)
    (hD : |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s 0 z| ≤ 2*P^(-(0.27:ℝ)))
    (hDist : |Flow.liftJet v 0 (z/U)|+δ ≤ N*P^(μ-0.5))
    (hK₀ : 16*Real.exp 1 ≤ K) (hK₁ : 6*N^3 ≤ K) (hK₂ : (2*C+4*C^2)*N ≤ K)
    (hJ : (j:ℝ)=P*(s+τ))
    (hk : Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U) ≠ 0)
    (hScale : P/U/|Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)| ≤ K*P^(a-w)) :
    |(j:ℝ)/ν-rationalCenter P U (Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U))
      (logCurvature u X)| ≤ 3*K^2*P^(-(0.189:ℝ)) := by
  let t := z/U
  let x := X+Flow.liftJet v 0 t
  let k := Flow.liftJet v 2 t/Flow.liftJet v 1 t
  let B := -(Real.log (Flow.liftJet v 1 (t+s))-Real.log (Flow.liftJet v 1 t))/δ
  have hp := zero_lt_one.trans_le hP
  have hC : 0 ≤ C := zero_le_one.trans J.positive
  have hK : 0 ≤ K := (show 0 ≤ 16*Real.exp 1 by positivity).trans hK₀
  have hB₁ : |chordLog u δ x-B| ≤ K*P^(-(0.27:ℝ)) := by
    have hArg := J.fast_chord_argument_small (x := x) (t := t) hδ hSmall
    have H := J.fast_slope_small_chord hδ (x := x) rfl hδ' rfl rfl hδN hArg hD
    change |chordLog u δ x-B| ≤ _ at H
    exact H.trans ((show (8*Real.exp 1)*(2*P^(-(0.27:ℝ)))=16*Real.exp 1*P^(-(0.27:ℝ)) by ring).trans_le
      (mul_le_mul_of_nonneg_right hK₀ (by positivity)))
  have hPos : 0 < Flow.liftJet v 1 t := (show (0:ℝ)<1/2 by norm_num).trans_le (J.psi t).1
  have hFast : |k| ≤ N*P^(0.495:ℝ) := by
    unfold k
    rw [abs_div,abs_of_pos hPos]
    refine ((div_le_div₀ ((abs_nonneg _).trans (J.sharp t)) (J.sharp t)
      (by norm_num) (J.psi t).1).trans_eq (show C*P^(0.495:ℝ)/(1/2)=2*C*P^(0.495:ℝ) by ring)).trans
      (mul_le_mul_of_nonneg_right hN₁ (by positivity))
  have hTaylor := rational_log_linear (u := t) (s := s) hP hC (fun x => (J.psi x).1)
    (J.dψ 1) (J.dψ 2) J.sharp J.third
  have hB₂ : |B-rationalTarget P U k ((j:ℝ)/ν)| ≤ K*P^(-0.379+μ-2*w) := by
    have H := rational_B₀_error (p := fun y => Real.log (Flow.liftJet v 1 y)) (u := t) (k := k) hP hU hδ hN hμ hν' hτ hU' hδL hFast hs
      (mul_le_mul_of_nonneg_right hN₀ (by positivity : 0 ≤ P^(0.995:ℝ))) le_rfl hTaylor hε
    have hTarget := rational_target_grid (P := P) (U := U) (k := k) (s := s) (ν := ν) (j := j) hp.ne' hU.ne' hν.ne' (by rwa [hτ] at hJ)
    rw [← hτ] at hTarget
    rw [hTarget]
    exact H.trans (mul_le_mul_of_nonneg_right hK₁ (by positivity))
  have hB₃ : |chordLog u δ x-logCurvature u X| ≤ K*P^(-0.36+μ) := by
    refine (J.chord_log_near hP (x := x) (y := X) hδ).trans ?_
    have hx : x-X=Flow.liftJet v 0 t := by dsimp [x,t]; ring
    rw [hx]
    refine (mul_le_mul_of_nonneg_left hDist (show 0 ≤ (2*C+4*C^2)*P^(0.14:ℝ) by positivity)).trans ?_
    rw [show (2*C+4*C^2)*P^(0.14:ℝ)*(N*P^(μ-0.5)) =
      ((2*C+4*C^2)*N)*(P^(0.14:ℝ)*P^(μ-0.5)) by ring,← Real.rpow_add hp,
      show (0.14:ℝ)+(μ-0.5)= -0.36+μ by ring]
    exact mul_le_mul_of_nonneg_right hK₂ (by positivity)
  exact rational_center_paper hP hU hk hK ha hw hμ' hScale hB₁ hB₂ hB₃

end Flow.EndpointJets
end KAM.III
