import KAM.III.RationalHaloSegment
import KAM.III.RationalActualB
import KAM.III.RationalIntervalData
import KAM.III.RationalPlanLedgerWindow

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip Set Finset Polynomial

theorem rational_interval_source {P U L ν : ℕ} {ell w C T K M R N₀ : ℝ}
    {u v : Seq} {A : ℝ → ℝ}
    (scale : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (budget : RationalCenterBudget P C (2*R)) (hR : 0 ≤ R)
    (hP : 1 < (P:ℝ)) (hT : T=(P:ℝ)^(0.5-rationalA+w))
    (hU₂ : (P:ℝ) ≤ 2*(U:ℝ)^2) (hRlate : R ≤ (P:ℝ)^(0.19:ℝ))
    {i : Fin 8} (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hε : max 0 (alpha-ell) ≤ 0.00958)
    {I : Cells.Arc U} (hI : I∈bright.arcs)
    {z : ℝ} (hz : z/(U:ℝ)∈Icc I.left I.right)
    (hChart : ∀ x∈Icc 0 (Cells.step U), |Flow.liftJet v 0 x| ≤ 3*(P:ℝ)^(-(0.5:ℝ)))
    {j : ℤ} (hj : j∈Cells.nearby P U ν R w)
    (hChoice : rationalFinalChoice P U T ell w i ν j)
    {p : ℝ[X]} (hApprox : Slow.Approximation P u p) {a b : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hM : 512 ≤ N₀) (hM₀ : 8*max C 10 ≤ N₀) (hM₁ : 6*budget.N^3 ≤ N₀)
    (hM₂ : 3*(2*C+4*C^2) ≤ N₀)
    (hMlate : 8*N₀^2 ≤ (P:ℝ)^(0.00053:ℝ))
    (hBand : let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
      ∀ x∈Icc a b, |p.eval x-rationalTarget P U k ((rationalLabel ν j):ℝ)| ≤ (P:ℝ)^(-(0.025:ℝ))) :
    let q := rationalLabel ν j
    let g := rationalLabelGroup P U T q
    let n₀ := max 0 (rationalBinExp P g.2+0.01458-w+2*rationalBinExp P g.1)
    Nonempty {d : RationalSignedIntervalData u v P U ν z (Cells.shift P U ν j) L N₀ w
      (rationalBinExp P g.1) n₀ a b // d.ledger=rationalPlanLedger P w ell g ν} := by
  let q := rationalLabel ν j
  let g := rationalLabelGroup P U T q
  let μ := rationalLagExp P ν
  let s := Cells.shift P U ν j
  let d : SignedNearCoordinates v U ν z s := ⟨(ν:ℝ)/U,rfl⟩
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hν₀ : 0 < ν := (Finset.mem_Ico.mp hν).1
  have hn : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν₀
  have hνEq := rationalLagExp_eq hP hν₀
  have hμ := rationalLagExp_in_slowLag hP i hε hν
  have hL : 0 < (L:ℝ) := by rw [scale.size]; positivity
  have hLo : (P:ℝ)^(1.505-b₀) ≤ L := by rw [scale.size]; exact pow_order hP.le scale.lower
  have hHi : (L:ℝ) ≤ lStar P := by rw [scale.size,lStar,kStar,← Real.rpow_add hp]; exact pow_order hP.le scale.upper
  have hU₁ : (U:ℝ)^2 ≤ P := by
    have H := pow_le_pow_left₀ hU.le scale.mesh_hi 2
    rw [show (0.5:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow,Real.sq_sqrt hp.le] at H
    exact H
  have hT₀ : 0 < T := by rw [hT]; positivity
  have hR₀ : 0 ≤ 2*R := by positivity
  have hNear := rational_layout_near hP.le hU scale.mesh_lo scale.mesh_hi hν₀ hνEq hμ.1 hR scale.top
  have hgeom := J.near_fine_geometry hP.le hU scale.mesh_lo scale.mesh_hi (z:=z) hνEq rfl
    hμ.1 hμ.2 scale.start hR₀ budget.near (hNear.2 j hj)
  have hδ : 0 < d.delta := hgeom.1.shift_pos
  have hδBand : (1/2:ℝ) ≤ (U:ℝ)*d.delta/(ν:ℝ) ∧ (U:ℝ)*d.delta/(ν:ℝ) ≤ 2 := by
    rw [congrArg (fun y : ℝ => (U:ℝ)*d.delta/y) hνEq]
    exact ⟨hgeom.1.dl,hgeom.1.du⟩
  have hδL : (ν:ℝ)/(2*U) ≤ d.delta := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(U:ℝ))).2
    linarith only [(le_div_iff₀ hn).1 hδBand.1]
  have hδU : d.delta ≤ 2*(ν:ℝ)/U := by
    apply (le_div_iff₀ hU).2
    linarith only [(div_le_iff₀ hn).1 hδBand.2]
  have hsHalo := rational_near_shift_halo_bound hP.le hU scale.mesh_lo scale.mesh_hi hν₀
    hνEq hμ.1 hμ.2 hR hRlate scale.start scale.top hj
  have hSeg := rational_halo_segment hp hU hz hsHalo
  have hTargetSize := rational_actual_target_scale J bright hI hp.le hU hn hT₀ d hδ hδL hδU hSeg
  have hQsize := rational_plan_label_dyadic hP q hChoice.2.2.1
  have hDisp := rational_displacement_exact (U:=(U:ℝ)) (T:=T) hp hU ν hν₀ j
  rw [← rationalShift_cells] at hDisp
  have hBphys : (P:ℝ)^(rationalBinExp P g.2)/N₀ ≤ |d.target| ∧
      |d.target| ≤ N₀*(P:ℝ)^(rationalBinExp P g.2) := by
    have hMax : (10:ℝ) ≤ max C 10 := le_max_right _ _
    have hMden : 4*max C 10 ≤ N₀ := by linarith only [hMax,hM₀]
    have hMpos : 0 < 4*max C 10 := by linarith only [hMax]
    change (U:ℝ)*|s|/ν*T/(4*max C 10) ≤ |d.target| ∧ _ at hTargetSize
    change (U:ℝ)*|s|/ν*T = rationalLabelSize P U T q at hDisp
    rw [hDisp] at hTargetSize
    refine ⟨?_,?_⟩
    · exact ((div_le_div_of_nonneg_left (Real.rpow_nonneg hp.le _) hMpos hMden).trans
        (div_le_div_of_nonneg_right hQsize.2.2.1 hMpos.le)).trans hTargetSize.1
    · refine hTargetSize.2.trans ((mul_le_mul_of_nonneg_left hQsize.2.2.2.le
        (by linarith only [hMax] : 0 ≤ 4*max C 10)).trans ?_)
      rw [show 4*max C 10*(2*(P:ℝ)^(rationalBinExp P g.2)) =
        (8*max C 10)*(P:ℝ)^(rationalBinExp P g.2) by ring]
      exact mul_le_mul_of_nonneg_right hM₀ (Real.rpow_nonneg hp.le _)
  have hδE : |d.delta-d.τ|/d.τ ≤ budget.N*(P:ℝ)^(-0.437+ -w) := by
    have hτ : 0 < d.τ := div_pos hn hU
    calc
      _ = |(d.delta-d.τ)/d.τ| := by rw [abs_div,abs_of_pos hτ]
      _ = |d.delta/d.τ-1| := by congr 1; field_simp [hτ.ne']
      _ ≤ 2*(2*R)*(P:ℝ)^(-0.437-w) := hgeom.2
      _ ≤ _ := by rw [sub_eq_add_neg]; exact mul_le_mul_of_nonneg_right budget.cover (by positivity)
  have hS : (U:ℝ)*|s| ≤ budget.N*(P:ℝ)^(-0.437+μ-w) :=
    (hNear.2 j hj).trans (mul_le_mul_of_nonneg_right (show 2*R ≤ budget.N by linarith only [budget.cover,hR])
      (by positivity))
  have hJ : (j:ℝ)=(P:ℝ)*(s+(ν:ℝ)/U) := by
    dsimp [s]
    rw [rationalShift_cells]
    exact rationalShift_index hp.ne' ν j
  have hB0 := rational_actual_B_error J hP.le hU scale.mesh_lo hn hνEq hμ.1 hμ.2 scale.start
    (by linarith only [budget.Nlarge]) budget.Nnorm budget.Nsize hS hJ d hδ hδL
    (by simpa only [sub_eq_add_neg] using hδE)
  let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
  let B₀ := rationalTarget P U k q
  have hBerr : |d.target-B₀| ≤ N₀*(P:ℝ)^(-(0.0255:ℝ)) := by
    have H := mul_le_mul hM₁ (pow_order hP.le (by norm_num : -(0.223:ℝ)≤ -0.0255))
      (by positivity) (by linarith only [hM])
    exact (by simpa only [B₀,k,SignedNearCoordinates.t,q,rationalLabel,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using hB0.trans H)
  have hApp (x : ℝ) (hx : x∈Icc a b) : |logCurvature u x-p.eval x| ≤ N₀*(P:ℝ)^(-(0.0255:ℝ)) := by
    have hx₀ : 0 ≤ x := ha.trans hx.1
    have hx₁ : x ≤ 1 := hx.2.trans hb
    refine (hApprox.2 x (by rw [abs_of_nonneg hx₀]; linarith only [hx₁])).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hM])
  have hC₀ : 0 ≤ C := zero_le_one.trans J.positive
  have hOrigin (_x : ℝ) (_hx : _x∈Icc a b) :
      |logCurvature u (_x+Flow.liftJet v 0 (z/U))-logCurvature u _x| ≤ N₀*(P:ℝ)^(-(0.20:ℝ)) := by
    have hX : z/(U:ℝ)∈Icc 0 (Cells.step U) := ⟨I.start.trans hz.1,hz.2.trans I.last⟩
    have H := J.logCurvature_lipschitz hP.le _x (_x+Flow.liftJet v 0 (z/U))
    rw [show _x+Flow.liftJet v 0 (z/U)-_x=Flow.liftJet v 0 (z/U) by ring] at H
    refine H.trans ((mul_le_mul_of_nonneg_left (hChart _ hX) (by positivity)).trans ?_)
    rw [show (2*C+4*C^2)*(P:ℝ)^(0.14:ℝ)*(3*(P:ℝ)^(-(0.5:ℝ))) =
      (3*(2*C+4*C^2))*((P:ℝ)^(0.14:ℝ)*(P:ℝ)^(-(0.5:ℝ))) by ring,← Real.rpow_add hp]
    exact mul_le_mul hM₂ (pow_order hP.le (by norm_num)) (by positivity) (by linarith only [hM])
  have hDomain := hChoice.2.2.2
  have hσ := hDomain.exponent_window.1
  rw [(rationalPlanLedger_coords P w ell g ν).2.2.1] at hσ
  let record := rational_plan_interval_data (z:=z) (g:=g) J hP hU scale.mesh_lo scale.mesh_hi hU₁ hU₂ hL scale.size hLo hHi
    hν₀ hμ.1 hμ.2 scale.start hR₀ budget.near (hNear.2 j hj) hDomain hab (by linarith only [hM])
    (by linarith only [hM]) hσ hMlate ⟨hBphys.1,hBphys.2,hBerr⟩ hBand hApp hOrigin
  refine ⟨⟨record,?_⟩⟩
  unfold record rational_plan_interval_data
  generalize rationalPlanLedger_coords P w ell g ν = proof
  rcases proof with ⟨_,_,_,_,_⟩
  rfl

end KAM.III
