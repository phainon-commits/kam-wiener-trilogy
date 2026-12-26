import KAM.III.RationalBudgetSchema
import KAM.III.RationalBrightCenter
import KAM.III.RationalFinalAtom
import KAM.III.SlowCoarse

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip Set Finset Polynomial

theorem rational_cell_label_center {P U L ν : ℕ} {ell w C T K M R : ℝ}
    {u v : Seq} {A : ℝ → ℝ} (scale : Cells.Scale P U L ell w)
    (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (budget : RationalCenterBudget P C (2*R)) (hR : 0 ≤ R)
    (hP : 1 < (P:ℝ)) (hT : T=(P:ℝ)^(0.5-rationalA+w))
    {i : Fin 8} (hν : ν∈Finset.Ico 1 (slowLag P ell i))
    (hε : max 0 (alpha-ell) ≤ 0.00958)
    {I : Cells.Arc U} (hI : I∈bright.arcs)
    {z : ℝ} (hz : z∈Icc (0:ℝ) 1) (hHalo : z/(U:ℝ)∈Bright.haloSet P I)
    (hChart : ∀ x∈Icc 0 (Cells.step U), |Flow.liftJet v 0 x| ≤ 3*(P:ℝ)^(-(0.5:ℝ)))
    {j : ℤ} (hj : j∈Cells.nearby P U ν R w) (n : ℤ)
    (hD : |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν ((ν:ℝ)/U) ((n:ℝ)/U)
        (Cells.shift P U ν j) 0 z| ≤ 2*(P:ℝ)^(-(0.27:ℝ))) :
    let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
    |((rationalLabel ν j):ℝ)-rationalCenter P U k (logCurvature u ((n:ℝ)/U))| ≤
      3*budget.K^2*(P:ℝ)^(-(0.189:ℝ)) := by
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hp := zero_lt_one.trans hP
  have hν₀ := (Finset.mem_Ico.mp hν).1
  have hν' := rationalLagExp_eq hP hν₀
  have hμ := rationalLagExp_in_slowLag hP i hε hν
  have hNear := rational_layout_near hP.le hU scale.mesh_lo scale.mesh_hi hν₀ hν' hμ.1 hR scale.top
  have hJ : (j:ℝ)=(P:ℝ)*(Cells.shift P U ν j+(ν:ℝ)/U) := by
    rw [rationalShift_cells]
    exact rationalShift_index hp.ne' ν j
  exact rational_bright_actual_center J bright hI hP.le hU scale.mesh_lo scale.mesh_hi hT rationalA_range.2
    (scale.top.trans (by linarith only [rationalA_range.1])) hν₀ hν' hμ.1 hμ.2 scale.start
    (by positivity) budget.cover budget.Nlarge budget.Nnorm budget.Nsize budget.near
    budget.Kexp budget.Kshift budget.Kcurv budget.Kscale budget.small hz hHalo hChart
    (hNear.2 j hj) hJ hD

end KAM.III
