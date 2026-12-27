import KAM.Supplement.SlopePhase

/-! A fixed sparse support count gives uniform decay even with escaping frequencies. -/
noncomputable section
namespace KAM.Supplement
open KAM.I.Strip MeasureTheory Real
open KAM.III.Profile Filter Topology
open scoped ComplexConjugate


theorem logLoss_zero (m : ℕ) : Tendsto (logLoss m) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun η : ℝ => 3 / η) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
  exact (tendsto_log_atTop.comp he).const_div_atTop _

/-- Uniform in the central Fourier row. No condition is imposed on the ratios
between the frequencies. -/
theorem sparseOsc : SparseOsc := by
  intro s p L hs hd hr hL
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall
    (fun _ => hb.trans_le (Real.iSup_nonneg fun _ => norm_nonneg _)), ?_⟩
  intro ε hε
  have h₀ := (logLoss_zero s).eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))
  have h₁ : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨η,hη₀,hη,hη'⟩ := (h₀.and h₁).exists
  let τ := ε / 3 * η
  have ht : 0 < τ := by unfold τ; positivity
  have hh : τ / η = ε / 3 := mul_div_cancel_right₀ _ hη.ne'
  have hn := hL.div_const (τ ^ 2)
  rw [zero_div] at hn
  filter_upwards [hn.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))] with n h
  apply lt_of_le_of_lt (ciSup_le fun b => phase_osc_error (hs n) (hd n) (hr n) b ht hη hη')
  have he : 2 * π * (↑(L n) / (2 * π * phaseRate (p n))) =
      (L n:ℝ) / phaseRate (p n) := by
    have := hr n
    field_simp
  change ↑(L n) / phaseRate (p n) / τ ^ 2 < ε / 3 at h
  rw [oscError,he,hh,zero_div]
  linarith

end KAM.Supplement
