import KAM.III.RationalFineBudget

noncomputable section
namespace KAM.III
open Classical Set Finset KAM.I.Strip

theorem rational_fine_local_jet_actual {P U L ν : ℕ} {ell w C R T K M : ℝ} {u v : Seq} {A : ℝ → ℝ}
    (s : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (B : RationalFineBudget P C R) (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (hU' : (P:ℝ)^(0.4950501:ℝ) ≤ U) (hR : 0 ≤ R)
    (hT : T=(P:ℝ)^(0.5-rationalA+w))
    {i : Fin 8} (hP : 1 < (P:ℝ)) (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hε : max 0 (alpha-ell) ≤ 0.00958) {j : ℤ} (hj : j∈Cells.nearby P U ν R w)
    (hChoice : rationalFinalChoice P U T ell w i ν j)
    {I : Cells.Arc U} (hI : I∈bright.arcs) (n : ℤ) {z : ℝ}
    (hz : z/(U:ℝ)∈Icc I.left I.right)
    (hSmall : |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U)
      (Cells.shift P U ν j) 0 z| ≤ (P:ℝ)^(-(0.025:ℝ))) :
    let g := rationalLabelGroup P U T (rationalLabel ν j)
    let k := rationalPlanLedger P w ell g ν
    |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U)
      (Cells.shift P U ν j) 5 z| ≤ B.jetConstant*(P:ℝ)^(k.lam/100000) := by
  let q := rationalLabel ν j
  let g := rationalLabelGroup P U T q
  let μ := rationalLagExp P ν
  let x := Cells.shift P U ν j
  let d : SignedNearCoordinates v U ν z x := ⟨(ν:ℝ)/U,rfl⟩
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr s.mesh
  have hν₀ := (Finset.mem_Ico.mp hν).1
  have hn : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν₀
  have hν' := rationalLagExp_eq hP hν₀
  have hμ := rationalLagExp_in_slowLag hP i hε hν
  have hT₀ : 0 < T := by rw [hT]; positivity
  have hN : 0 ≤ B.N := by linarith only [B.Nnear,hR]
  have hNear := (rational_layout_near hP.le hU s.mesh_lo s.mesh_hi hν₀ hν' hμ.1 hR s.top).2 j hj
  have hs := hNear.trans (mul_le_mul_of_nonneg_right B.Nnear (by positivity))
  have H := (J.near_fine_geometry hP.le hU s.mesh_lo s.mesh_hi (z:=z) hν' rfl
    hμ.1 hμ.2 s.start hN B.near hs).1
  have hδBand : (1/2:ℝ) ≤ (U:ℝ)*d.delta/(ν:ℝ) ∧ (U:ℝ)*d.delta/(ν:ℝ) ≤ 2 := by
    rw [congrArg (fun y : ℝ => (U:ℝ)*d.delta/y) hν']
    exact ⟨H.dl,H.du⟩
  have hδL : (ν:ℝ)/(2*U) ≤ d.delta := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(U:ℝ))).2
    linarith only [(le_div_iff₀ hn).1 hδBand.1]
  have hδU : d.delta ≤ 2*(ν:ℝ)/U := by
    apply (le_div_iff₀ hU).2
    linarith only [(div_le_iff₀ hn).1 hδBand.2]
  have hHalo := rational_near_shift_halo_bound hP.le hU s.mesh_lo s.mesh_hi hν₀ hν' hμ.1 hμ.2
    hR B.collar s.start s.top hj
  have hSegment := rational_halo_segment hp hU hz hHalo
  have hTarget := rational_actual_target_scale J bright hI hp.le hU hn hT₀ d H.shift_pos hδL hδU hSegment
  have hDy := rational_plan_label_dyadic hP q hChoice.2.2.1
  have hDisp := rational_displacement_exact (U:=(U:ℝ)) (T:=T) hp hU ν hν₀ j
  rw [← rationalShift_cells] at hDisp
  change (U:ℝ)*|x|/ν*T = rationalLabelSize P U T q at hDisp
  have hσ := (Ledger.Domain.exponent_window hChoice.2.2.2).1
  rw [(rationalPlanLedger_coords P w ell g ν).2.2.1] at hσ
  have hX : (10:ℝ) ≤ max C 10 := le_max_right _ _
  have hTarget' : |d.target| ≤ B.N*(P:ℝ)^(rationalBinExp P g.2) := by
    have hSize : |d.target| ≤ 4*max C 10*((U:ℝ)*|x|/ν*T) := hTarget.2
    refine hSize.trans ?_
    rw [hDisp]
    have H₀ := mul_le_mul_of_nonneg_left hDy.2.2.2.le (by linarith only [hX] : 0 ≤ 4*max C 10)
    refine H₀.trans ?_
    change (4*max C 10)*(2*(P:ℝ)^(rationalBinExp P g.2)) ≤ _
    rw [show (4*max C 10)*(2*(P:ℝ)^(rationalBinExp P g.2)) =
      (8*max C 10)*(P:ℝ)^(rationalBinExp P g.2) by ring]
    exact mul_le_mul_of_nonneg_right B.Nheight (Real.rpow_nonneg hp.le _)
  have hScale : ((U:ℝ)*|x|/(ν:ℝ))*T ≤ B.N*(P:ℝ)^(rationalBinExp P g.2) := by
    rw [hDisp]
    exact hDy.2.2.2.le.trans (mul_le_mul_of_nonneg_right (by linarith only [B.Nheight,hX])
      (by positivity))
  have hW : (P:ℝ)^(0.4950501:ℝ)/T ≤ B.N*(P:ℝ)^(0.00965-w) := by
    rw [hT,← Real.rpow_sub hp]
    refine (pow_order hP.le (show (0.4950501:ℝ)-(0.5-rationalA+w) ≤ 0.00965-w by
      linarith only [rationalA_range.2])).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by linarith only [B.Nheight,hX])
  have hArg := rational_near_argument_small hP.le hU s.mesh_lo (zero_le_one.trans J.positive) hN
    s.start hμ.2 H.shift.2 hs B.argument
  dsimp only
  rw [rationalPlanLedger_lam]
  exact J.fine_local_c5 hP.le hU s.mesh_lo s.mesh_hi hU' hν' rfl hμ.1 hμ.2
    s.start s.top hN B.near hs hT₀ hScale hW hσ hSmall B.Mpos B.jet ⟨hTarget',hArg⟩ 5 le_rfl

end KAM.III
