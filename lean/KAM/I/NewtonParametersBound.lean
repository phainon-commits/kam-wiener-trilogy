import KAM.I.NewtonParametersBand

/-! A local force bound on each parameter line, with no common band hypothesis. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Newton.Parameters
open Strip
variable {F : ℂ → Strip.Seq} {S : Set ℂ}

theorem local_bound (ho : IsOpen S) (hf : Hol S F) (hF : ∀ z ∈ S, FiniteBand (F z))
    {x : ℂ} (hx : x ∈ S) (R : ℝ) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧ ∃ M, Bound U R M F := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  obtain ⟨N,hN⟩ := common_band (x := x) (F := F) hr
    (fun i => (hf i).mono hs) (fun z hz => hF z (hs hz))
  let g := fun z => ∑ i ∈ Wiener.indices N, mass R (F z) i
  have hg : ContinuousAt g x := by
    have hc : ContinuousOn g S := continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (hf i).continuousOn.norm
    exact hc.continuousAt (ho.mem_nhds hx)
  obtain ⟨d,hd,he⟩ := Metric.mem_nhds_iff.mp
    (hg.eventually (gt_mem_nhds (show g x < g x + 1 by linarith)))
  let U := ball x r ∩ ball x d
  refine ⟨U,isOpen_ball.inter isOpen_ball,⟨mem_ball_self hr,mem_ball_self hd⟩,
    fun _ hz => hs hz.1,g x + 1,?_⟩
  intro z hz
  have hm (i : ℤ) (hi : i ∉ Wiener.indices N) : mass R (F z) i = 0 := by
    simp only [Wiener.mem_indices,not_le] at hi
    simp [mass,hN z hz.1 i hi]
  refine ⟨summable_of_ne_finset_zero hm,?_⟩
  rw [size,tsum_eq_sum hm]
  exact le_of_lt (he hz.2)

end KAM.I.Newton.Parameters
