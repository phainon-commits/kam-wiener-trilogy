import KAM.III.RationalBandTarget
import KAM.III.RationalSignedInterval
import KAM.III.RationalLogSize
import KAM.III.BrightLayer

noncomputable section
namespace KAM.III
open Set KAM.I.Strip

theorem Flow.EndpointJets.widen {u v : Seq} {U P C C' : ℝ}
    (J : Flow.EndpointJets u v U P C) (hU : 0 ≤ U) (hP : 0 ≤ P) (hC : C ≤ C') :
    Flow.EndpointJets u v U P C' :=
  ⟨J.positive.trans hC,J.dψ,J.dA,J.psi,
    (fun k hk t => (J.chart k hk t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))),
    J.slope,
    (fun t => (J.first t).trans (mul_le_mul_of_nonneg_right hC (by positivity))),
    (fun k hk t => (J.rest k hk t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))),
    (fun t => (J.sharp t).trans (mul_le_mul_of_nonneg_right hC (by positivity))),
    (fun t => (J.third t).trans (mul_le_mul_of_nonneg_right hC (by positivity)))⟩

theorem rational_actual_target_scale {u v : Seq} {P C ν z s T M K : ℝ} {U : ℕ}
    {A : ℝ → ℝ} (J : Flow.EndpointJets u v U P C)
    (B : Bright.Layer P U T (Flow.liftJet v 2) A M K) {I : Cells.Arc U} (hI : I∈B.arcs)
    (hP : 0 ≤ P) (hU : 0 < (U:ℝ)) (hν : 0 < ν) (hT : 0 < T)
    (g : SignedNearCoordinates v U ν z s)
    (hδ₀ : 0 < g.delta) (hδ₁ : ν/(2*U) ≤ g.delta) (hδ₂ : g.delta ≤ 2*ν/U)
    (hArc : Icc (min g.t (g.t+s)) (max g.t (g.t+s)) ⊆ Bright.haloSet P I) :
    let C' := max C 10
    (U*|s|/ν)*T/(4*C') ≤ |g.target| ∧ |g.target| ≤ 4*C'*((U*|s|/ν)*T) := by
  let C' := max C 10
  have hC : 0 < C' := (by norm_num : (0:ℝ)<10).trans_le (le_max_right _ _)
  have hFactor : T/C' ≤ T := div_le_self hT.le (by
    have H := le_max_right C (10:ℝ)
    dsimp only [C']
    linarith only [H])
  have hHi (x : ℝ) (hx : x∈Icc (min g.t (g.t+s)) (max g.t (g.t+s))) :
      |Flow.liftJet v 2 x| ≤ C'*T :=
    (B.collar_abs hT.le hI (hArc hx)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hT.le)
  obtain ⟨σ,hσ,hcol⟩ := B.collar I hI
  have hLo : (∀ x∈Icc (min g.t (g.t+s)) (max g.t (g.t+s)), T/C' ≤ Flow.liftJet v 2 x) ∨
      (∀ x∈Icc (min g.t (g.t+s)) (max g.t (g.t+s)), Flow.liftJet v 2 x ≤ -(T/C')) := by
    rcases hσ with hσ|hσ
    · exact .inl (fun x hx => hFactor.trans (by simpa only [hσ,one_mul] using (hcol x (hArc hx)).1))
    · exact .inr (fun x hx => by
        have H := (hcol x (hArc hx)).1
        rw [hσ,neg_one_mul] at H
        linarith only [hFactor,H])
  exact (J.widen hU.le hP (le_max_left _ _)).rational_center_log_size hT hU hν hδ₀ hδ₁ hδ₂ hHi hLo

end KAM.III
