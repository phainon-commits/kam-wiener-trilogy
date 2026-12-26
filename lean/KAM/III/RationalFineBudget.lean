import KAM.III.RationalBudgetSchema
import KAM.III.RationalFineActualPatch
import KAM.III.RationalHaloSegment
import KAM.III.RationalPlanLedgerWindow

noncomputable section
namespace KAM.III
open Classical Set Finset KAM.I.Strip

theorem rational_fine_global_deriv {P U L ν : ℕ} {ell w C R : ℝ} {u v : Seq}
    (s : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (hU' : (P:ℝ)^(0.4950501:ℝ) ≤ U) (B : RationalFineBudget P C R) (hR : 0 ≤ R)
    {i : Fin 8} (hP : 1 < (P:ℝ)) (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hε : max 0 (alpha-ell) ≤ 0.00958) {j : ℤ} (hj : j∈Cells.nearby P U ν R w)
    (n : ℤ) (z : ℝ) :
    |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U)
      (Cells.shift P U ν j) 1 z| ≤ rationalJetCost C*(2+B.N)*(P:ℝ)^(0.059:ℝ) := by
  let h := Cells.shift P U ν j
  let d := (ν:ℝ)/U+Flow.liftJet v 0 (z/U+h)-Flow.liftJet v 0 (z/U)
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr s.mesh
  have hν₀ := (Finset.mem_Ico.mp hν).1
  have hν' := rationalLagExp_eq hP hν₀
  have hμ := rationalLagExp_in_slowLag hP i hε hν
  have hNear := (rational_layout_near hP.le hU s.mesh_lo s.mesh_hi hν₀ hν' hμ.1 hR s.top).2 j hj
  have hN : 0 ≤ B.N := by linarith only [B.Nnear,hR]
  have hs := hNear.trans (mul_le_mul_of_nonneg_right B.Nnear (by positivity))
  have H := (J.near_fine_geometry hP.le hU s.mesh_lo s.mesh_hi (z:=z) hν' rfl
    hμ.1 hμ.2 s.start hN B.near hs).1
  exact J.global_fast_slope_jets hP.le hU' (Nat.cast_pos.mpr hν₀) hν' (δ:=d) rfl
    H.shift_pos.le (by rw [hν']; exact H.du) hN s.start hs 1 (by norm_num)

end KAM.III
