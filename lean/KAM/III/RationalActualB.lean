import KAM.III.RationalBrightCenter
import KAM.III.RationalSignedInterval

noncomputable section
namespace KAM.III
open KAM.I.Strip Set

theorem rational_actual_B_error {u v : Seq} {P U C ν w μ z s N : ℝ} {j : ℤ}
    (J : Flow.EndpointJets u v U P C)
    (hP : 1 ≤ P) (hU : 0 < U) (hU₀ : P^(0.5:ℝ) ≤ 2*U)
    (hν : 0 < ν) (hν' : ν=P^μ) (hμ : 0 ≤ μ) (hμ' : μ ≤ 0.156) (hw : 0 ≤ w)
    (hN : 1 ≤ N) (hN₀ : 2*C+4*C^2 ≤ N) (hN₁ : 2*C ≤ N)
    (hS : U*|s| ≤ N*P^(-0.437+μ-w))
    (hIndex : (j:ℝ)=P*(s+ν/U))
    (g : SignedNearCoordinates v U ν z s)
    (hδ : 0 < g.delta) (hδ' : ν/(2*U) ≤ g.delta)
    (hE : |g.delta-g.τ|/g.τ ≤ N*P^(-0.437-w)) :
    let k := Flow.liftJet v 2 g.t/Flow.liftJet v 1 g.t
    |g.target-rationalTarget P U k ((j:ℝ)/ν)| ≤ 6*N^3*P^(-0.223:ℝ) := by
  let k := Flow.liftJet v 2 g.t/Flow.liftJet v 1 g.t
  have hp := zero_lt_one.trans_le hP
  have hC : 0 ≤ C := zero_le_one.trans J.positive
  have hPos : 0 < Flow.liftJet v 1 g.t := (by norm_num : (0:ℝ)<1/2).trans_le (J.psi g.t).1
  have hFast : |k| ≤ N*P^(0.495:ℝ) := by
    unfold k
    rw [abs_div,abs_of_pos hPos]
    refine ((div_le_div₀ ((abs_nonneg _).trans (J.sharp g.t)) (J.sharp g.t)
      (by norm_num) (J.psi g.t).1).trans_eq (show C*P^(0.495:ℝ)/(1/2)=2*C*P^(0.495:ℝ) by ring)).trans
      (mul_le_mul_of_nonneg_right hN₁ (by positivity))
  have hTaylor := rational_log_linear (u := g.t) (s := s) hP hC (fun x => (J.psi x).1)
    (J.dψ 1) (J.dψ 2) J.sharp J.third
  have H := rational_B₀_error (p := fun y => Real.log (Flow.liftJet v 1 y)) (u := g.t) (k := k)
    hP hU hδ hN hμ hν' g.τ_eq hU₀ hδ' hFast hS
    (mul_le_mul_of_nonneg_right hN₀ (by positivity : 0 ≤ P^(0.995:ℝ))) le_rfl hTaylor hE
  have hTarget := rational_target_grid (P := P) (U := U) (k := k) (s := s) (ν := ν) (j := j)
    hp.ne' hU.ne' hν.ne' hIndex
  rw [← g.τ_eq] at hTarget
  dsimp only
  rw [hTarget]
  exact H.trans (mul_le_mul_of_nonneg_left (pow_order hP (by linarith)) (by positivity))

end KAM.III
