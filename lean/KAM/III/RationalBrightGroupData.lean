import KAM.III.RationalGroupLabels
import KAM.III.RationalCellBand

noncomputable section
namespace KAM.III
open Classical Finset Set KAM.I.Strip

theorem rational_bright_group_data {P U L : ℕ} {ell w C T K M R : ℝ}
    {u v : Seq} {A : ℝ → ℝ}
    (scale : Cells.Scale P U L ell w) (J : Flow.EndpointJets u v U P C)
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M K)
    (hP : 1 < (P:ℝ)) (hT : T=(P:ℝ)^(0.5-rationalA+w))
    (hSep : 8 < (P:ℝ)^(0.00059:ℝ)) (i : Fin 8)
    {I : Cells.Arc U} (hI : I∈bright.arcs) {z : ℝ} (hz : z/(U:ℝ)∈Ioc I.left I.right)
    (g : ℤ×ℤ) :
    let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
    let B (q : ℚ) := rationalTarget P U k q
    let Q := rationalGroupLabels P U (slowLag P ell i) T R w g
    let n₀ := max 0 (rationalBinExp P g.2+0.01458-w+2*rationalBinExp P g.1)
    ((Q.card:ℝ) ≤ 820000*(P:ℝ)^n₀) ∧
      (∀ q∈Q, ∀ r∈Q, q≠r → 2*(P:ℝ)^(-(0.025:ℝ)) < |B q-B r|) := by
  let k := Flow.liftJet v 2 (z/U)/Flow.liftJet v 1 (z/U)
  let Q := rationalGroupLabels P U (slowLag P ell i) T R w g
  let n₀ := max 0 (rationalBinExp P g.2+0.01458-w+2*rationalBinExp P g.1)
  have hp := zero_lt_one.trans hP
  have hU : 0 < (U:ℝ) := Nat.cast_pos.mpr scale.mesh
  have hT₀ : 0 < T := by rw [hT]; positivity
  have hHalo := rational_halo_of_arc_mem hp hz
  have hk := rational_bright_target_factors J bright hP.le hU scale.mesh_lo scale.mesh_hi hT
    (scale.top.trans (by linarith only [rationalA_range.1])) hI hHalo
  have hFast := bright.collar_abs hT₀.le hI hHalo
  have hψ := J.psi (z/U)
  have hkU : |k| ≤ 20*T := by
    have hψ₀ : 0 < Flow.liftJet v 1 (z/U) := (by norm_num : (0:ℝ)<1/2).trans_le hψ.1
    dsimp [k]
    rw [abs_div,abs_of_pos hψ₀]
    exact (div_le_div₀ (by positivity) hFast.2 (by norm_num) hψ.1).trans_eq (by ring)
  have hQden (q : ℚ) (hq : q∈Q) := (mem_filter.mp (mem_filter.mp hq).1).2.1
  have hQsize (q : ℚ) (hq : q∈Q) := (mem_filter.mp (mem_filter.mp hq).1).2.2
  have hQkey (q : ℚ) (hq : q∈Q) := (mem_filter.mp hq).2
  refine ⟨?_,rational_group_targets_separated hP.le hU hk.2.2.2 scale.top hSep hQden⟩
  refine (rational_dyadic_target_count hP hU hT₀ (C:=(40:ℝ)) le_rfl rationalA_range.2
    hkU hk.2.2.2 hQsize hQkey).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (show 0 ≤ (P:ℝ)^n₀ by positivity)

end KAM.III