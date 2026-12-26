import KAM.I.NewtonParametersJoint

/-! Fréchet differentiability, without a finite dimension restriction. -/
open Filter Topology Metric Asymptotics
noncomputable section
namespace KAM.I.Newton.Parameters
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable {f : E → Y} {x : E} {R B : ℝ}

theorem Local.diff (h : Local f x R B) : HasFDerivAt f h.linear x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun v : E => ‖v‖/R*(2*B)/R) (𝓝 0) (𝓝 0) := by
    simpa using (((show Tendsto (fun x : E => x) (𝓝 0) (𝓝 0) from tendsto_id).norm.div_const R).mul_const (2*B)).div_const R
  filter_upwards [ht.eventually (gt_mem_nhds hε),ball_mem_nhds (0:E) (half_pos h.pos)]
    with v hv hv'
  exact (h.estimate v (by simpa using (mem_ball.mp hv').le)).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hv) (norm_nonneg _))

theorem joint {S : Set E} (ho : IsOpen S)
    (hl : ∀ y v z, y + z • v ∈ S → DifferentiableAt ℂ (ray f y v) z)
    (hb : ∀ y ∈ S, ‖f y‖ ≤ B) : DifferentiableOn ℂ f S := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hm {y : E} (hy : ‖y-x‖ ≤ 2*(r/2)) : y ∈ S :=
    hs (mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))
  have h : Local f x (r/2) B :=
    ⟨half_pos hr,fun y hy => hb y (hm hy),fun y v z hz => hl y v z (hm hz)⟩
  exact h.diff.differentiableAt.differentiableWithinAt

end KAM.I.Newton.Parameters
