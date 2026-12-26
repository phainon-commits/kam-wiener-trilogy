import KAM.III.RationalNearReady
import KAM.III.RationalBrightInsert
import KAM.III.RationalBrightPointwise
import KAM.III.RationalBrightRemainder
import KAM.III.RationalLayerBounds
import KAM.III.RationalMesh

noncomputable section
namespace KAM.III
open Classical Finset Set MeasureTheory KAM.I.Strip

theorem rational_pair_carrier_bounds {P U L : ℕ} {ell w : ℝ}
    (scale : Cells.Scale P U L ell w) (hP : 1 < (P:ℝ)) :
    (P:ℝ)^(1.505-b₀) ≤ L ∧ (L:ℝ) ≤ lStar P ∧ max 0 (alpha-ell) ≤ 0.00958 := by
  have hp := zero_lt_one.trans hP
  have hL₀ : (P:ℝ)^(1.505-b₀) ≤ L := by rw [scale.size]; exact pow_order hP.le scale.lower
  have hL₁ : (L:ℝ) ≤ lStar P := by
    rw [scale.size,lStar,kStar,← Real.rpow_add hp]
    exact pow_order hP.le scale.upper
  have hε := (carrierSlack_exponents hP hL₀ hL₁).2.1
  exact ⟨hL₀,hL₁,by simpa only [carrierSlack,scale.size,logPower_rpow hP] using hε⟩

set_option maxHeartbeats 900000 in
theorem rational_signed_pair {P U L : ℕ} {ω t ell C K Kχ : ℝ}
    {u v Jt Jd : Seq} {a : RationalNearParameters}
    (scale₀ : Cells.Scale P U L ell 0) (actual : Cells.Actual U ω P t C u v Jt Jd)
    (hP : 1 < (P:ℝ)) (hU₂ : (P:ℝ) ≤ 2*(U:ℝ)^2)
    (ready : RationalNearReady P C K Kχ a) (hK : 0 ≤ K) (hKχ : 0 ≤ Kχ)
    (hχB : ∀ x, |rationalCutoff x| ≤ 1) (hχD : ∀ x, |deriv rationalCutoff x| ≤ Kχ)
    (labelLaw : RationalLabelLaw P U) (intervalLaw : RationalIntervalLaw u v Jd P U L a.M rationalCutoff) :
    Cells.Signed P U L ell C K u v Jt Jd := by
  intro w hw₀ hw₁ M bright
  let T := Cells.level P w
  let scale := scale₀.change hw₀ hw₁
  let J := actual.data.jets
  let R := a.R
  have hR : 0 ≤ R := zero_le_one.trans ready.radius
  have hNear : 8*R ≤ (P:ℝ)^(0.437:ℝ) := by
    dsimp only [R]; linarith only [ready.center.near]
  have hT : T=(P:ℝ)^(0.5-rationalA+w) := rfl
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hU' := rational_scaled_mesh hP.le scale.mesh_lo ready.mesh
  have hU₁ : (U:ℝ)^2 ≤ P := by
    have H := pow_le_pow_left₀ hU.le scale.mesh_hi 2
    rwa [show (0.5:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow,Real.sq_sqrt hp.le] at H
  have hε := (rational_pair_carrier_bounds scale hP).2.2
  have hDom : 16*C^2*(P:ℝ)^(0.0484:ℝ) ≤ T := by
    refine (mul_le_mul_of_nonneg_right ready.dominance (by positivity)).trans ?_
    rw [← Real.rpow_add hp,hT]
    exact pow_order hP.le (by linarith only [hw₀,rationalA_range.2])
  have hSep : 8 < (P:ℝ)^(0.00059:ℝ) := by
    have H := ready.fine.separation
    linarith only [H,J.positive]
  obtain ⟨p,hApprox⟩ := actual.coarse
  obtain ⟨r,hρ,hvM⟩ := actual.fast_mem
  have hv : Continuous (value v) := continuous_iff_continuousAt.mpr fun x => (Cells.value_deriv hρ hvM x).continuousAt
  obtain ⟨ρ,hρ₀,htM,hdM⟩ := actual.strip
  have ht : Continuous (value Jt) := continuous_iff_continuousAt.mpr fun x => (Cells.value_deriv hρ₀ htM x).continuousAt
  have hd : Continuous (value Jd) := continuous_iff_continuousAt.mpr fun x => (Cells.value_deriv hρ₀ hdM x).continuousAt
  have hF : Continuous (Flow.liftJet u 0) :=
    continuous_iff_continuousAt.mpr fun x => (actual.data.slow x).continuousAt
  have hG : 0 ≤ rationalNearGroupCount := by
    unfold rationalNearGroupCount
    have H := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  refine ⟨slowClass P p U,R,a.total,ready.radius,ready.radius_lo,ready.total_late,?_⟩
  intro i
  let D := slowLag P ell i
  let cls := slowClass P p U
  let Jc := Cells.plan (U:=U) P (id : Cells.Arc U → Cells.Arc U) cls i
  let V := Cells.layout P U bright.arcs
  let b := Bright.normalizedWeight U (Cells.cutoff P w v)
  let e := a.E₀*(P:ℝ)^(-w-0.00012)
  have hD := (slowLag_bounds hP.le i hε).1
  have hSizes := rational_planned_label_sizes (D:=D) hP.le hU scale.mesh_lo scale.mesh_hi hT hR hw₁
    ready.late₀ ready.late₃ labelLaw
  have hGroups := rational_planned_group_bound hP.le hw₀ hw₁ hSizes
  have hInsert (ν : ℕ) (hν : ν∈Finset.Ico 1 D) :
      (∑ c ∈ V, ‖∫ z in (0:ℝ)..1,
        (rationalChunkKernel (Jc c) b (Flow.liftJet u 0) v Jt Jd L P ν R w z-
          rationalFinalKernel (Jc c) b u v Jd P ν L R w T ell i z)‖) ≤ e := by
    refine (rational_bright_insert scale actual bright ready.fine hP hU' hU₁ hT hR hK hNear
      ready.large hDom ready.jet i cls hν hε hG hGroups hKχ hχB hχD hv).trans ?_
    rw [ready.fine_N,ready.fine_M]
    exact mul_le_mul_of_nonneg_right ready.cost₀ (by positivity)
  let disc (ν : ℕ) c z := ‖rationalFinalRemainder (Jc c) b u v Jd P ν L R w T ell i z‖
  have hAvg := rational_uniform_lag_error hD (show 0 ≤ e by exact mul_nonneg ready.cost₀_nonneg (by positivity))
    (fun _ => e) (fun _ _ => le_rfl)
  have hRem (z : ℝ) (hz : z∈Icc (0:ℝ) 1) :
      (∑ ν ∈ Finset.Ico 1 D, ∑ c ∈ V, disc ν c z)/(D:ℝ) ≤ a.E₁*(P:ℝ)^(-w-0.00012) := by
    exact (rational_bright_remainder (Jd:=Jd) scale J bright ready.center hR hP hT hDom ready.large i hε
      hz actual.chart hApprox ready.H_lo ready.H_cover ready.H_late ready.late₀ ready.late₁
      ready.late₂ ready.B_lo ready.B_late ready.B_prof labelLaw hχB).trans
      (mul_le_mul_of_nonneg_right ready.costDiscard (by positivity))
  have hPer (z : ℝ) (_hz : z∈Icc (0:ℝ) 1) (g : ℤ×ℤ) (hg : g∈rationalPlanGroups P U D T R w) :
      (∑ ν ∈ Finset.Ico 1 D, ∑ c ∈ V,
        ‖rationalFinalGroup (Jc c) b u v Jd P ν L R w T ell i z g‖)/(D:ℝ) ≤
      a.E₁*(P:ℝ)^(-w-0.0002) := by
    exact (rational_bright_final_group scale J bright ready.center hR hP hT hU₂ ready.fine.collar hSep
      hDom ready.large i hε z g hg (fun q hq => (hSizes q hq).2) actual.chart hApprox
      ready.M_lo ready.M_h ready.M_N ready.M_C ready.M_late ready.H_lo ready.H_cover ready.H_late
      intervalLaw hχB).trans (mul_le_mul_of_nonneg_right ready.costRegular (by positivity))
  exact rational_layer_from_bounds (P:=P) (L:=L) (p:=p) (w:=w) (ell:=ell) (R:=R)
    bright J i hD scale.mesh hP.le ready.cost₀_nonneg ready.cost₁_nonneg
    actual.period hF hv ht hd hχB (fun _ => e) disc hInsert hAvg (fun _ _ _ _ _ _ => le_rfl)
    hRem (hGroups.trans (mul_le_mul_of_nonneg_right ready.costG (sq_nonneg _)))
    (fun z hz g hg => by simpa only [show (0.00020:ℝ)=0.0002 by norm_num] using hPer z hz g hg)

end KAM.III
