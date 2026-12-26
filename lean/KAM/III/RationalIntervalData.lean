import KAM.III.RationalBandTarget
import KAM.III.RationalActualGroup
import KAM.III.RationalNearGeometry

noncomputable section
namespace KAM.III
open KAM.I.Strip Polynomial Set

def rational_plan_interval_data {u v : Seq} {P U L z s w ell M N a b B₀ C : ℝ} {ν : ℕ}
    (J : Flow.EndpointJets u v U P C)
    (hP : 1 < P) (hU : 0 < U) (hU₀ : P^(0.5:ℝ) ≤ 2*U) (hU₁ : U ≤ P^(0.5:ℝ))
    (hU₂ : U^2 ≤ P) (hU₃ : P ≤ 2*U^2)
    (hL : 0 < L) (hLexp : L=P^ell) (hLo : P^(1.505-b₀) ≤ L) (hHi : L ≤ lStar P)
    (hν : 0 < ν) (hμ : 0 ≤ rationalLagExp P ν) (hμ' : rationalLagExp P ν ≤ 0.156)
    (hw : 0 ≤ w) (hN : 0 ≤ N) (hN' : 4*N ≤ P^(0.437:ℝ))
    (hs : U*|s| ≤ N*P^(-0.437+rationalLagExp P ν-w))
    {g : ℤ×ℤ} (hDomain : Ledger.Domain (rationalPlanLedger P w ell g ν))
    (hab : a ≤ b) (hM : 4 ≤ M) (hM₁ : 1 ≤ M)
    (hσ : -(0.02447:ℝ) ≤ rationalBinExp P g.2)
    (hLate : 8*M^2 ≤ P^(0.00053:ℝ)) {bc : ℝ[X]}
    (hTarget : let d : SignedNearCoordinates v U ν z s := ⟨ν/U,rfl⟩
      P^(rationalBinExp P g.2)/M ≤ |d.target| ∧
        |d.target| ≤ M*P^(rationalBinExp P g.2) ∧ |d.target-B₀| ≤ M*P^(-(0.0255:ℝ)))
    (hBand : ∀ x ∈ Icc a b, |bc.eval x-B₀| ≤ P^(-(0.025:ℝ)))
    (hApprox : ∀ x ∈ Icc a b, |logCurvature u x-bc.eval x| ≤ M*P^(-(0.0255:ℝ)))
    (hOrigin : ∀ x ∈ Icc a b,
      |logCurvature u (x+Flow.liftJet v 0 (z/U))-logCurvature u x| ≤ M*P^(-(0.20:ℝ))) :
    RationalSignedIntervalData u v P U ν z s L M w (rationalBinExp P g.1)
      (max 0 (rationalBinExp P g.2+0.01458-w+2*rationalBinExp P g.1)) a b := by
  let p := rationalPlanLedger P w ell g ν
  let d : SignedNearCoordinates v U ν z s := ⟨ν/U,rfl⟩
  obtain ⟨hPW,hPG,hPS,hPM,hPE⟩ := rationalPlanLedger_coords P w ell g ν
  have hνEq := rationalLagExp_eq hP hν
  have hGeom := (J.near_fine_geometry hP.le hU hU₀ hU₁ (z:=z) hνEq rfl hμ hμ' hw hN hN' hs).1
  have hDen : U*d.delta/(ν:ℝ) ∈ Icc (1/2:ℝ) 2 := by
    rw [congrArg (fun q : ℝ => U*d.delta/q) hνEq]
    exact ⟨hGeom.dl,hGeom.du⟩
  have hCarrier := carrierSlack_exponents hP hLo hHi
  have hLog : logPower P L=ell := by rw [hLexp,logPower_rpow hP]
  have hE : p.e/100000=carrierSlack P L := by rw [hPE,carrierSlack,hLog]
  have hLam := physical_lambda_budget hP hU hL (Nat.cast_pos.mpr hν) hU₂ hU₃
    (z:=p) hPM hE hCarrier.2.2.1 hCarrier.2.2.2 hDen
  have hμGeom : FineGeometry P U (p.mu/100000) d.delta d.left d.right := by
    rw [hPM]
    exact hGeom
  have hCount := rational_band_allowance_exponent p
  rw [hPW,hPG,hPS] at hCount
  have hM₀ : 0 < M := by linarith
  refine ⟨p,hDomain,(by rw [hPM]; exact hνEq),hPW,hPG,hCount,hab,hμGeom,?_,?_,?_⟩
  · rw [hPS]
    exact ⟨hTarget.1,hTarget.2.1⟩
  · exact ⟨(div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)).trans hLam.1,
      hLam.2.trans (mul_le_mul_of_nonneg_right hM (by positivity))⟩
  · exact rational_coarse_translate hP.le hM₁ hσ hLate hTarget.1 hTarget.2.2 hBand hApprox hOrigin

end KAM.III
