import KAM.III.RationalCellBand
import KAM.III.RationalMaskValue
import KAM.III.RationalLabelSizeRange
import KAM.III.RationalPairLaw

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip Set Finset Polynomial

theorem rational_atom_small_choice {P U L ν : ℕ} {ell w C T K M R H B₀ : ℝ}
    {u v Jd : Seq} {A : ℝ → ℝ} (scale : Cells.Scale P U L ell w)
    (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (budget : RationalCenterBudget P C (2*R)) (hR : 0 ≤ R)
    (hP : 1 < (P:ℝ)) (hT : T=(P:ℝ)^(0.5-rationalA+w))
    {p : ℝ[X]} (hApprox : Slow.Approximation P u p) {n : ℤ} (hn : n∈Cells.cells U)
    {i : Fin 8} (hi : slowClass P p U n=i) (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hε : max 0 (alpha-ell) ≤ 0.00958)
    {I : Cells.Arc U} (hI : I∈bright.arcs) {z : ℝ} (hz : z∈Icc (0:ℝ) 1)
    (hChart : ∀ x∈Icc 0 (Cells.step U), |Flow.liftJet v 0 x| ≤ 3*(P:ℝ)^(-(0.5:ℝ)))
    {j : ℤ} (hj : j∈Cells.nearby P U ν R w)
    (hNoShort : ¬rationalShortLag P ell w i ν)
    (hDen : ((rationalLabel ν j).den:ℝ) ≤ (P:ℝ)^(w+0.00012))
    (labelLaw : RationalLabelLaw P U)
    (hH₀ : 20 ≤ H) (hH₁ : 3*budget.K^2 ≤ H) (hLate : H^2+1 ≤ (P:ℝ)^(0.0005:ℝ))
    (hLate₀ : 16 ≤ (P:ℝ)^(0.0006:ℝ)) (hLate₁ : 128 ≤ (P:ℝ)^(0.00001:ℝ))
    (hLate₂ : 4 ≤ (P:ℝ)^(0.00053:ℝ))
    (hB₀ : 41 ≤ B₀) (hB₁ : B₀ ≤ (P:ℝ)^(0.00005:ℝ))
    (hB₂ : B₀*(2*C+1) ≤ (P:ℝ)^(0.00015:ℝ))
    {a : ℝ → ℝ} (hAtom : rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n≠0) :
    rationalFinalChoice P U T ell w i ν j := by
  let q := rationalLabel ν j
  let g := rationalLabelGroup P U T q
  let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hT₀ : 0 < T := by rw [hT]; positivity
  have haW : w ≤ rationalA := scale.top.trans (by linarith only [rationalA_range.1])
  have hDist := labelLaw q (hDen.trans (pow_order hP.le (by linarith only [scale.top])))
  have hSize := rational_small_label_size_lower hP.le hU scale.mesh_lo scale.mesh_hi hT
    rationalA_range.2 scale.top hLate₀ hDen hDist
  have hSize₀ : 0 < rationalLabelSize P U T q := (Real.rpow_pos_of_pos hp _).trans_le hSize
  have hScales := rational_plan_label_dyadic hP q hSize₀
  have hSig := rational_band_exponent_lower hP hU scale.mesh_lo hT rationalA_range.2
    (Nat.cast_pos.mpr q.den_pos) hScales.2.1.le hDist hScales.2.2.2.le hLate₁
  have hGamma := rational_plan_gamma (U:=(U:ℝ)) (W:=T) hP q hDen
  have hFlo := rational_band_exponent_floor scale.top (by linarith only [hGamma.2]) hSig
  have hAtom' := rational_final_atom_support I i z j n hP.le hAtom
  have hHalo := rational_halo_of_arc_mem hp hAtom'.1.1
  have hFast := bright.collar_abs hT₀.le hI hHalo
  have hψ := J.psi (z/U)
  have hψ₀ : 0 < Flow.liftJet v 1 (z/U) := (by norm_num : (0:ℝ)<1/2).trans_le hψ.1
  have hK₀ : T/2 ≤ |k| := by
    dsimp [k]
    rw [abs_div,abs_of_pos hψ₀]
    exact div_le_div₀ (by positivity) hFast.1 hψ₀ hψ.2
  have hK₁ : |k| ≤ 20*T := by
    dsimp [k]
    rw [abs_div,abs_of_pos hψ₀]
    exact (div_le_div₀ (by positivity) hFast.2 (by norm_num) hψ.1).trans_eq (by ring)
  have hB := rational_cell_atom_band scale J bright budget hR hP hT hν hε hI hz hChart hj hn
    hApprox hH₀ hH₁ hLate hAtom
  have hB₀' := rational_dyadic_B₀_compare hP hU hT₀ hSize₀ hK₀ hK₁
  have hCmp := rational_mask_value_compare hP.le hB₀ hFlo hLate₂ le_rfl
    hB₀'.1 hB₀'.2 (by simpa only [abs_sub_comm] using hB)
  have hN := Finset.mem_Ico.mp hn
  have hnx : |(n:ℝ)/U| ≤ 3 := by
    have hN₀ : 0 ≤ (n:ℝ) := by exact_mod_cast hN.1
    have hN₁ : (n:ℝ) ≤ U := by exact_mod_cast hN.2.le
    rw [abs_of_nonneg (div_nonneg hN₀ hU.le)]
    exact (div_le_iff₀ hU).2 (by linarith only [hN₁,hU])
  have hProf : |p.eval ((n:ℝ)/U)| ≤ (2*C+1)*(P:ℝ)^(0.0484:ℝ) := by
    have H₀ := abs_sub_le (p.eval ((n:ℝ)/U)) (logCurvature u ((n:ℝ)/U)) 0
    rw [sub_zero,sub_zero,abs_sub_comm (p.eval ((n:ℝ)/U))] at H₀
    have hErr : (P:ℝ)^(-0.0255:ℝ) ≤ (P:ℝ)^(0.0484:ℝ) :=
      pow_order hP.le (by norm_num)
    exact H₀.trans ((add_le_add ((hApprox.2 _ hnx).trans hErr)
      (J.logCurvature_global_bound ((n:ℝ)/U))).trans_eq (by ring))
  have hLow := rational_nonshort_lag_lower hP (Finset.mem_Ico.mp hν).1 hNoShort
  have hHigh := rational_class_lag_upper hP hν
  rw [← hi] at hLow hHigh
  have hDomain := rational_plan_ledger_of_mask hP (show 1 ≤ B₀ by linarith)
    (show 0 ≤ 2*C+1 by linarith [J.positive]) hB₁ hB₂ scale.start scale.top hε q hDen hSig
    hCmp.1 hCmp.2 hProf hLow hHigh
  exact ⟨hNoShort,hDen,hSize₀,hDomain⟩

end KAM.III
