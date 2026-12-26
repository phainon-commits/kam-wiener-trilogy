import KAM.III.RationalFinePatchCost
import KAM.III.RationalActualCutoff

noncomputable section
namespace KAM.III
open Set KAM.I.Strip MeasureTheory

theorem rational_fine_patch_physical {u v : Seq} {P U C : ℝ}
    (J : Flow.EndpointJets u v U P C)
    (k : Ledger.Point) (hk : Ledger.Domain k)
    {L ν τ X s a b M K V J₅ : ℝ} {A A' : ℝ → ℂ}
    (hP : 1 ≤ P) (hU : 0 < U) (hν : 0 < ν) (hL : 0 < L)
    (hM : 1 ≤ M) (hK : 0 ≤ K) (hV : 0 ≤ V) (hJ : 0 ≤ J₅)
    (hab : a ≤ b)
    (hLength : (b-a)*((1+J₅)*P^(k.grid/100000)) ≤ 1)
    (hΛ : P^k.loExp/(2*M) ≤ ‖mode 1‖*(L*ν/U^2))
    (hχB : ∀ t, |rationalCutoff t| ≤ 1) (hχD : ∀ t, |deriv rationalCutoff t| ≤ K)
    (hslow : ∀ x, HasDerivAt (Flow.liftJet u 0) (Flow.slopeJet u 0 x) x)
    (hA : ∀ x, HasDerivAt A (A' x) x) (hAc : Continuous A')
    (hB : ∀ x ∈ Icc a b, ‖A x‖ ≤ 1) (hVar : (∫ x in a..b, ‖A' x‖) ≤ V)
    (h₅ : ∀ x ∈ Icc a b,
      |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s 5 x| ≤ J₅*P^(k.lam/100000)) :
    let D := fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s
    let φ := fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U τ X s
    ‖∫ x in a..b, ((rationalCutoff (D 0 x/P^(-(0.27:ℝ)))-
        rationalCutoff (D 0 x/P^(-k.betaExp)):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)‖ ≤
      (8*M*(rationalIBPCost 1 K+V))*P^(k.betaExp-k.loExp) := by
  let D := fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s
  let φ := fastPurePhase (Flow.liftJet u 0) (Flow.liftJet v 0) L U τ X s
  let F := (1+J₅)*P^(k.grid/100000)
  have hp := zero_lt_one.trans_le hP
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hβ : 0.27 ≤ k.betaExp := by
    have H := (Ledger.all_bounds hk).beta.1
    unfold Ledger.Point.betaExp
    linarith only [H]
  have hη : P^(-k.betaExp) ≤ P^(-(0.27:ℝ)) := pow_order hP (by linarith)
  have hWidth : (J₅*P^(k.lam/100000))/F^5 ≤ P^(-k.betaExp) := by
    have H := rational_cutoff_width_scale (β:=k.betaExp) (lam:=k.lam/100000) hP hJ
      (B:=1+J₅) (by linarith) (by linarith)
    rw [(rational_fine_grid_spread hk).2.1] at H
    exact H
  have H := rational_fine_patch_cost (η₁:=P^(-k.betaExp)) (η₀:=P^(-(0.27:ℝ)))
    (Λ:=L*ν/U^2) (F:=F) (M:=1) (K:=K) (C₅:=J₅*P^(k.lam/100000))
    (by positivity) hη (by positivity) (by dsimp [F]; positivity) hab hLength zero_le_one hK
    (by positivity) rationalCutoff_hasDeriv rationalCutoff_deriv_continuous hχB hχD
    (fun _ => rationalCutoff_one) (fun _ => rationalCutoff_zero) D hA hAc
    (fun _ => J.pure_phase_hasDeriv_slopeJet hU.ne' hν.ne' hslow)
    (fun m _ x => fastSlopeJet_hasDeriv hU.ne' J.dA J.dψ m x) hB h₅ hWidth hVar
  refine H.trans ?_
  have hR : 0 ≤ rationalIBPCost 1 K+V := by
    unfold rationalIBPCost
    positivity
  calc
    _ ≤ (4*(rationalIBPCost 1 K+V))/(P^(-k.betaExp)*(P^k.loExp/(2*M))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hΛ (by positivity))
    _ = _ := by
      rw [show P^(-k.betaExp)*(P^k.loExp/(2*M))=(P^(-k.betaExp)*P^k.loExp)/(2*M) by ring,
        div_div_eq_mul_div,← Real.rpow_add hp,div_eq_mul_inv,← Real.rpow_neg hp.le]
      rw [show -(-k.betaExp+k.loExp)=k.betaExp-k.loExp by ring]
      ring

end KAM.III
