import KAM.III.RationalBrightAmplitude

noncomputable section
namespace KAM.III
open KAM.I.Strip MeasureTheory Set Finset

theorem rational_bright_initial_insert {P U L ν : ℕ} {ell w C K M T R Kχ : ℝ}
    {u v Jt Jd : Seq} {A gt gd : ℝ → ℝ}
    (scale : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (i : Fin 8) (cls : ℤ → Fin 8) (hK : 0 ≤ K) (hR : 0 ≤ R) (hKχ : 0 ≤ Kχ)
    (hP : 1 < (P:ℝ)) (hν : ν ∈ Finset.Ico 1 (slowLag P ell i))
    (hU' : (P:ℝ)^(0.4950501:ℝ) ≤ U) (hN : 8*R ≤ (P:ℝ)^(0.437:ℝ))
    (hf : ∀ x, HasDerivAt (Flow.liftJet u 0) (Flow.slopeJet u 0 x) x)
    (ht : ∀ x, HasDerivAt (value Jt) (gt x) x) (hd : ∀ x, HasDerivAt (value Jd) (gd x) x)
    (htc : Continuous gt) (hdc : Continuous gd)
    (htB : ∀ x, |gt x| ≤ (P:ℝ)^(-(0.8:ℝ))) (hdB : ∀ x, |gd x| ≤ (P:ℝ)^(-(0.8:ℝ)))
    (hχB : ∀ t, |rationalCutoff t| ≤ 1) (hχD : ∀ t, |deriv rationalCutoff t| ≤ Kχ) :
    let S := Cells.layout P U bright.arcs
    let Jc := Cells.plan P id cls i
    let a := Bright.normalizedWeight U A
    let B := (2+rationalJetCost C*(2+2*R))*rationalIBPCost 1 Kχ+4*K
    let E := 16*‖mode 1‖
    (∑ b ∈ S, ‖∫ z in (0:ℝ)..1,
      (rationalChunkKernel (Jc b) a (Flow.liftJet u 0) v Jt Jd L P ν R w z-
        rationalMaskedChunk (Jc b) a u v Jt Jd L P ν R w rationalCutoff
          (fun _ => (P:ℝ)^(-(0.19:ℝ))) z)‖) ≤
      (6*R+1)*K*(B+E)*(P:ℝ)^(-w-0.034) := by
  let p := (P:ℝ)
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hν₀ : 0 < ν := (mem_Ico.mp hν).1
  have hνEq := rationalLagExp_eq hP hν₀
  have hL : 0 < (L:ℝ) := by rw [scale.size]; positivity
  have hL₀ : p^(1.505-b₀) ≤ L := by rw [scale.size]; exact pow_order hP.le scale.lower
  have hL₁ : (L:ℝ) ≤ lStar p := by rw [scale.size,lStar,kStar,← Real.rpow_add hp]; exact pow_order hP.le scale.upper
  have hε := (carrierSlack_exponents hP hL₀ hL₁).2.1
  have hε' : max 0 (alpha-ell) ≤ 0.00958 := by
    simpa only [carrierSlack,scale.size,logPower_rpow hP] using hε
  have hμ := rationalLagExp_in_slowLag hP i hε' hν
  have hNear := rational_layout_near hP.le hU scale.mesh_lo scale.mesh_hi hν₀ hνEq hμ.1 hR scale.top
  have hU₂ : (U:ℝ)^2 ≤ p := by
    have H := pow_le_pow_left₀ hU.le scale.mesh_hi 2
    rw [show (0.5:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow,Real.sq_sqrt hp.le] at H
    exact H
  have hΛ := rational_initial_lambda_lower hP.le hU hU₂ hνEq hL₀
  have hnorm : 1 ≤ ‖mode 1‖ := by rw [norm_mode]; norm_num; linarith [Real.pi_gt_three]
  have hΛ' := hΛ.trans (le_mul_of_one_le_left (by positivity : 0 ≤ (L:ℝ)*(ν:ℝ)/U^2) hnorm)
  have ha : Continuous (Bright.normalizedWeight U A) :=
    bright.regular.cont.comp (continuous_id.div_const _)
  have hv : Continuous (value v) := by
    have H : Continuous (Flow.liftJet v 0) := continuous_iff_continuousAt.mpr fun x => (J.dψ 0 x).continuousAt
    convert H.sub continuous_id using 1
    funext x
    simp [Flow.liftJet]
  have htc' : Continuous (value Jt) := continuous_iff_continuousAt.mpr fun x => (ht x).continuousAt
  have hdc' : Continuous (value Jd) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hfc : Continuous (Flow.liftJet u 0) := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hCjet : 0 ≤ rationalJetCost C := rationalJetCost_nonneg (zero_le_one.trans J.positive)
  have hCibp : 0 ≤ rationalIBPCost 1 Kχ := by unfold rationalIBPCost; positivity
  refine rational_plan_mask_insert bright.arcs id cls i J hP.le scale.mesh hR hK
    (by positivity) (by positivity) bright.count hNear.1 hΛ' (.inl ⟨rfl,rfl⟩)
    ha (fun z => bright.regular.bound (z/U)) hfc hv htc' hdc' hχB ?_
  intro b hb j hj n _hn
  have hb₀ : b.1∈bright.arcs := (mem_product.mp hb).1
  let s := Cells.shift P U ν j
  obtain ⟨F',hAmp⟩ := rational_bright_first_amplitude (ν:=ν) (s:=s) bright hb₀ n hP.le scale.mesh
    scale.mesh_lo hL.le hL₁ ht hd htc hdc htB hdB
  have H := rational_first_kernel_error (β:=0.19) (ζ:=0.216) (A':=F') J b.1 n hP.le hU
    scale.mesh_lo scale.mesh_hi hU' hL hνEq hμ.1 hμ.2 scale.start
    (show 0 ≤ 2*R by positivity) (by linarith only [hN]) (hNear.2 j hj)
    (by norm_num) (by positivity) (by positivity) hKχ hχB hχD hf hAmp
  dsimp only at H ⊢
  simpa only [id_eq,show 2*(2*K)=4*K by ring,show 2*(8*‖mode 1‖)=16*‖mode 1‖ by ring] using H

end KAM.III
