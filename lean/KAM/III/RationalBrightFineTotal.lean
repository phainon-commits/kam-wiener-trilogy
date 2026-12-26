import KAM.III.RationalBrightFineGroup
import KAM.III.RationalGlobalLabels

noncomputable section
namespace KAM.III
open Classical Finset Set KAM.I.Strip MeasureTheory

theorem rational_bright_fine_total {P U L ν : ℕ} {ell w C R T K M Kχ t G : ℝ}
    {u v Jd : Seq} {A gd : ℝ → ℝ}
    (s : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (B : RationalFineBudget P C R) (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (hU' : (P:ℝ)^(0.4950501:ℝ) ≤ U) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hT : T=(P:ℝ)^(0.5-rationalA+w)) (hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ T)
    (i : Fin 8) (cls : ℤ → Fin 8) (hP : 1 < (P:ℝ))
    (hν : ν∈Finset.Ico 1 (slowLag P ell i)) (hε : max 0 (alpha-ell) ≤ 0.00958)
    (hG : 0 ≤ G)
    (hGroups : ((rationalPlanGroups P U (slowLag P ell i) T R w).card:ℝ) ≤ G*(1+Real.log P)^2)
    (hKχ : 0 ≤ Kχ) (hχB : ∀ x, |rationalCutoff x| ≤ 1) (hχD : ∀ x, |deriv rationalCutoff x| ≤ Kχ)
    (hslow : ∀ x, HasDerivAt (Flow.liftJet u 0) (Flow.slopeJet u 0 x) x)
    (hv : Continuous (value v)) (hd : ∀ x, HasDerivAt (value Jd) (gd x) x)
    (hdc : Continuous gd) (hdB : ∀ x, |gd x| ≤ Flow.jetCost*U^3*High.gamma P t)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let V := 2*K+2*Flow.jetCost*‖mode 1‖
    let E := G*(K*((2+B.jetConstant)*(8*(rationalIBPCost 1 Kχ+V))))*(1+4/(0.00027:ℝ))^2
    let a := Bright.normalizedWeight U A
    let Jc := Cells.plan (U:=U) P (id : Cells.Arc U → Cells.Arc U) cls i
    (∑ j ∈ Cells.layout P U bright.arcs, ‖∫ z in (0:ℝ)..1,
      (rationalMaskedChunk (Jc j) a u v 0 Jd L P ν R w rationalCutoff (fun _ => (P:ℝ)^(-(0.27:ℝ))) z-
        rationalFinalKernel (Jc j) a u v Jd P ν L R w T ell i z)‖) ≤ E*(P:ℝ)^(-w-0.00012) := by
  let a := Bright.normalizedWeight U A
  let Jc := Cells.plan (U:=U) P (id : Cells.Arc U → Cells.Arc U) cls i
  let Q := rationalPlanGroups P U (slowLag P ell i) T R w
  let V := 2*K+2*Flow.jetCost*‖mode 1‖
  let E₀ := K*((2+B.jetConstant)*(8*(rationalIBPCost 1 Kχ+V)))
  let F (b : Cells.Arc U×ℕ) (g : ℤ×ℤ) :=
    rationalFineErrorGroup (P:=P) (ν:=ν) (Jc b) a u v Jd L R w T ell i g
  have ha : Continuous a := bright.regular.cont.comp (continuous_id.div_const _)
  have hF : Continuous (Flow.liftJet u 0) := continuous_iff_continuousAt.mpr fun x => (hslow x).continuousAt
  have hd₀ : Continuous (value Jd) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hInt (b : Cells.Arc U×ℕ) (g : ℤ×ℤ) : IntervalIntegrable (F b g) volume 0 1 :=
    (rational_fine_error_group_field (Jc b) i g J s.mesh ha
      (fun z => bright.regular.bound (z/U)) hF hv hd₀ hχB).integrate 0 1
  have hE₀ : 0 ≤ E₀ := by
    have hJ : 0 ≤ B.jetConstant := mul_nonneg
      (rationalJetCost_nonneg (zero_le_one.trans J.positive)) (by have := B.Mpos; positivity)
    have hχ : 0 ≤ rationalIBPCost 1 Kχ := by unfold rationalIBPCost; positivity
    have hJet := Flow.jetCost_pos.le
    dsimp [E₀,V]
    positivity
  dsimp only
  have hEq (b : Cells.Arc U×ℕ) :
      (∫ z in (0:ℝ)..1,
        (rationalMaskedChunk (Jc b) a u v 0 Jd L P ν R w rationalCutoff (fun _ => (P:ℝ)^(-(0.27:ℝ))) z-
          rationalFinalKernel (Jc b) a u v Jd P ν L R w T ell i z)) =
      ∑ g ∈ Q, ∫ z in (0:ℝ)..1, F b g z := by
    rw [intervalIntegral.integral_congr (fun z _ => rational_fine_error_groups_exact (Jc b) a u v Jd L R w T ell i z hν)]
    exact intervalIntegral.integral_finsetSum (fun g _ => hInt b g)
  change (∑ b ∈ Cells.layout P U bright.arcs, ‖∫ z in (0:ℝ)..1,
    (rationalMaskedChunk (Jc b) a u v 0 Jd L P ν R w rationalCutoff (fun _ => (P:ℝ)^(-(0.27:ℝ))) z-
      rationalFinalKernel (Jc b) a u v Jd P ν L R w T ell i z)‖) ≤ _
  simp_rw [hEq]
  refine (sum_le_sum (fun b (_ : b∈Cells.layout P U bright.arcs) => norm_sum_le Q
    (fun g => ∫ z in (0:ℝ)..1, F b g z))).trans ?_
  rw [sum_comm]
  refine rational_fine_error_groups Q hP.le hG hE₀ hGroups _ (fun g _ => ?_)
  exact rational_bright_fine_group_error s J B bright hU' hR hK hT hDom hP hν hε g cls
    hKχ hχB hχD hslow hv hd hdc hdB ht ht'

end KAM.III
