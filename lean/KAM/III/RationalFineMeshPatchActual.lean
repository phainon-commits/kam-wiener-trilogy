import KAM.III.RationalBrightAmplitude
import KAM.III.RationalClipPatch

noncomputable section
namespace KAM.III
open Classical Finset Set KAM.I.Strip MeasureTheory

theorem rational_fine_mesh_patch_actual {P U L ν : ℕ} {ell w C R T K M Kχ t : ℝ}
    {u v Jd : Seq} {A gd : ℝ → ℝ}
    (s : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (B : RationalFineBudget P C R) (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (hU' : (P:ℝ)^(0.4950501:ℝ) ≤ U) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hT : T=(P:ℝ)^(0.5-rationalA+w))
    {i : Fin 8} (hP : 1 < (P:ℝ)) (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hε : max 0 (alpha-ell) ≤ 0.00958) {j : ℤ} (hj : j∈Cells.nearby P U ν R w)
    (hChoice : rationalFinalChoice P U T ell w i ν j)
    {I : Cells.Arc U} (hI : I∈bright.arcs) (n : ℤ) (m : ℕ)
    (hKχ : 0 ≤ Kχ) (hχB : ∀ x, |rationalCutoff x| ≤ 1)
    (hχD : ∀ x, |deriv rationalCutoff x| ≤ Kχ)
    (hslow : ∀ x, HasDerivAt (Flow.liftJet u 0) (Flow.slopeJet u 0 x) x)
    (hd : ∀ x, HasDerivAt (value Jd) (gd x) x) (hdc : Continuous gd)
    (hdB : ∀ x, |gd x| ≤ Flow.jetCost*U^3*High.gamma P t)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let g := rationalLabelGroup P U T (rationalLabel ν j)
    let k := rationalPlanLedger P w ell g ν
    let F := (1+B.jetConstant)*(P:ℝ)^(k.grid/100000)
    let η₀ := (P:ℝ)^(-(0.27:ℝ))
    let η₁ := (P:ℝ)^(-k.betaExp)
    let V := 2*K+2*Flow.jetCost*‖mode 1‖
    ‖∫ z in rationalMeshNode F m..rationalMeshNode F (m+1),
      rationalFineDifference I (Bright.normalizedWeight U A) u v Jd L ν n
        (Cells.shift P U ν j) η₀ η₁ z‖ ≤
      (8*(rationalIBPCost 1 Kχ+V))*(P:ℝ)^(k.betaExp-k.loExp)/(U:ℝ) := by
  let p := (P:ℝ)
  let g := rationalLabelGroup P U T (rationalLabel ν j)
  let k := rationalPlanLedger p w ell g ν
  let F := (1+B.jetConstant)*p^(k.grid/100000)
  let η₀ := p^(-(0.27:ℝ))
  let η₁ := p^(-k.betaExp)
  let V := 2*K+2*Flow.jetCost*‖mode 1‖
  let l := rationalMeshNode F m
  let r := rationalMeshNode F (m+1)
  let x := Cells.shift P U ν j
  let a := Bright.normalizedWeight U A
  let a₀ := max l ((U:ℝ)*I.lo x)
  let b₀ := max a₀ (min r ((U:ℝ)*I.hi x))
  let f := rationalFineDifference I a u v Jd L ν n x η₀ η₁
  change ‖∫ z in l..r, f z‖ ≤ (8*(rationalIBPCost 1 Kχ+V))*p^(k.betaExp-k.loExp)/(U:ℝ)
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr s.mesh
  have hν₀ := (Finset.mem_Ico.mp hν).1
  have hU₂ : (U:ℝ)^2 ≤ p := by
    have H := pow_le_pow_left₀ hU.le s.mesh_hi 2
    rw [show (0.5:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow,Real.sq_sqrt hp.le] at H
    exact H
  have hL : 0 < (L:ℝ) := by rw [s.size]; positivity
  have hL' : (L:ℝ) ≤ lStar p := by rw [s.size,lStar,kStar,← Real.rpow_add hp]; exact pow_order hP.le s.upper
  have hk : Ledger.Domain k := hChoice.2.2.2
  have hC₅ : 0 ≤ B.jetConstant := by
    exact mul_nonneg (rationalJetCost_nonneg (zero_le_one.trans J.positive)) (by
      have hM := B.Mpos
      positivity)
  have hF : 0 < F := mul_pos (by linarith) (Real.rpow_pos_of_pos hp _)
  have hη₁ : 0 < η₁ := Real.rpow_pos_of_pos hp _
  have hη : η₁ ≤ η₀ := by
    apply pow_order hP.le
    have H := (Ledger.all_bounds hk).beta.1
    unfold Ledger.Point.betaExp
    linarith only [H]
  have hlr : l ≤ r := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) (by positivity)
  have hBconst : 0 ≤ rationalIBPCost 1 Kχ := by unfold rationalIBPCost; positivity
  have hc : 0 ≤ Flow.jetCost := Flow.jetCost_pos.le
  have hV : 0 ≤ V := by dsimp [V]; positivity
  by_cases hZ : (∫ z in l..r, f z)=0
  · rw [hZ,norm_zero]
    positivity
  obtain ⟨z₀,hz₀,hzArc,hzHit⟩ := rational_fine_patch_hit I hη₁ hη hlr hZ
  have hab : a₀ ≤ b₀ := le_max_left ..
  have hab' : a₀ < b₀ := by
    by_contra! h
    have hEq := le_antisymm hab h
    have hW := rational_kernel_weighted_on_patch I hU a (Flow.liftJet u 0) v 0 Jd L ν n x
      (fun z => rationalSlopeMask u v U ν n x η₀ rationalCutoff z-
        rationalSlopeMask u v U ν n x η₁ rationalCutoff z) hlr
    change ‖∫ z in l..r, f z‖ = _ at hW
    rw [show max (max l ((U:ℝ)*I.lo x)) (min r ((U:ℝ)*I.hi x)) =
      max l ((U:ℝ)*I.lo x) from hEq.symm,intervalIntegral.integral_same,norm_zero,zero_div] at hW
    exact hZ (norm_eq_zero.mp hW)
  have hClip := rational_clip_patch_inside I hU (s:=x) (l:=l) (r:=r) hab'
  have hLen : r-l ≤ 1/F := rational_mesh_length hF m
  have hLen' : (b₀-a₀)*F ≤ 1 := (le_div_iff₀ hF).1
    ((sub_le_sub hClip.2.1 hClip.1).trans hLen)
  have hGrid : 0.091 ≤ k.grid/100000 := by
    have H := (Ledger.all_bounds hk).grid.1
    linarith only [H]
  have hRpow : p^(-(k.grid/100000))= (p^(k.grid/100000))⁻¹ := Real.rpow_neg hp.le _
  have hSpan : r-l ≤ p^(-(k.grid/100000)) := hLen.trans (by
    rw [hRpow,← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp _)
      (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hDsmall (z : ℝ) (hz : z∈Icc l r) :
      |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U) x 0 z| ≤
        p^(-(0.025:ℝ)) := by
    have hG : 0 ≤ rationalJetCost C*(2+B.N) := by
      have H := B.Nheight
      have hC : 0 ≤ C := zero_le_one.trans J.positive
      exact mul_nonneg (rationalJetCost_nonneg hC) (by linarith only [B.Nnear,hR])
    have h := rational_patch_spread hP.le hG hGrid hSpan
      (fun z => fastSlopeJet_hasDeriv hU.ne' J.dA J.dψ (ν:=(ν:ℝ)) (τ:=(ν:ℝ)/U) (X:=(n:ℝ)/U) (s:=x) 0 z)
      (fun z _ => rational_fine_global_deriv s J hU' B hR hP hν hε hj n z)
      hz₀ hz hzHit
    refine h.trans ((mul_le_mul_of_nonneg_right B.spread (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add hp,show (0.007:ℝ)+ -0.032= -0.025 by norm_num]
  have h5 (z : ℝ) (hz : z∈Icc a₀ b₀) := rational_fine_local_jet_actual s J B bright hU' hR hT
    hP hν hε hj hChoice hI n (hClip.2.2.2.2.2 z hz).2 (hDsmall z (hClip.2.2.2.2.2 z hz).1)
  have hA_var := bright.clipped_product_variation s.mesh hI x
  have hA_comp :
      (∫ z in a₀..b₀, |rationalWeightProductDeriv a (Bright.normalizedWeightDeriv U A) ((U:ℝ)*x) z|) ≤ 2*K := by
    have H : Continuous (fun z => |rationalWeightProductDeriv a (Bright.normalizedWeightDeriv U A) ((U:ℝ)*x) z|) := by
      have ha : Continuous a := bright.regular.cont.comp (continuous_id.div_const _)
      have hd' := bright.normalized_deriv_cont
      unfold rationalWeightProductDeriv
      exact (((hd'.comp (continuous_id.add_const _)).mul ha).add
        ((ha.comp (continuous_id.add_const _)).mul hd')).abs
    exact (rational_integral_restrict_nonneg H (fun _ => abs_nonneg _) hClip.2.2.1 hab hClip.2.2.2.1).trans hA_var
  have hz x : HasDerivAt (value (0:Seq)) 0 x := by
    rw [show value (0:Seq)=(fun _ => (0:ℝ)) from by funext y; simp [value,eval]]
    exact hasDerivAt_const x (0:ℝ)
  obtain ⟨A',hDeriv,hAc,hNorm,hVar⟩ :=
    rational_phase_product_data (U:=(U:ℝ)) (L:=(L:ℝ)) (X:=(n:ℝ)/U) (τ:=(ν:ℝ)/U)
      (s:=x) (F:=0) hU hL.le bright.normalized_deriv bright.normalized_deriv_cont
      (fun z => bright.regular.bound (z/U)) hz hd continuous_const hdc (by simp) hdB hab hA_comp
  have hRate := direct_fast_phase_deriv_budget hP.le hU hU₂ hL.le hL' hc ht ht'
  have hLengthRate : (b₀-a₀)*p^(0.011:ℝ) ≤ 1 := by
    have HH := (sub_le_sub hClip.2.1 hClip.1).trans hSpan
    refine (mul_le_mul_of_nonneg_right HH (by positivity)).trans ?_
    rw [← Real.rpow_add hp,← Real.rpow_zero p]
    exact pow_order hP.le (by linarith only [hGrid])
  have hVar' : (∫ z in a₀..b₀, ‖A' z‖) ≤ V := by
    refine hVar.trans (add_le_add le_rfl ?_)
    rw [zero_add]
    have hRate' : ((L:ℝ)/U)*(2*(Flow.jetCost*U^3*High.gamma P t)) ≤
        2*Flow.jetCost*p^(0.011:ℝ) := by
      simpa only [mul_assoc] using hRate
    calc
      _ ≤ (b₀-a₀)*(‖mode 1‖*(2*Flow.jetCost*p^(0.011:ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hRate' (norm_nonneg (mode 1))) (sub_nonneg.mpr hab)
      _ = (2*Flow.jetCost*‖mode 1‖)*((b₀-a₀)*p^(0.011:ℝ)) := by ring
      _ ≤ 2*Flow.jetCost*‖mode 1‖ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hLengthRate (show 0 ≤ 2*Flow.jetCost*‖mode 1‖ by positivity)
  have hΛ := rational_fine_carrier_lower s hP hν₀ g
  have hΛ' : p^k.loExp/(2*1) ≤ ‖mode 1‖*((L:ℝ)*(ν:ℝ)/U^2) :=
    (div_le_self (by positivity) (by norm_num)).trans hΛ
  have H := rational_fine_actual_patch_error (a:=a) (A':=A') (L:=(L:ℝ)) (s:=x)
    (M:=1) (J₅:=B.jetConstant) J I n k hk hP.le hU hν₀ hL le_rfl hKχ hV hC₅ hlr hΛ'
    hχB hχD hslow ⟨hLen',by simpa only [physicalCorrection_eq_fast] using hDeriv,by simpa only [physicalCorrection_eq_fast] using hAc,
      by simpa only [physicalCorrection_eq_fast] using hNorm,hVar',h5⟩
  simpa only [f,η₀,η₁,mul_one] using H

end KAM.III
