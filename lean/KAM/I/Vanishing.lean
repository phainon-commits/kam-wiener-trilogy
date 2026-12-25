import KAM.I.Fractional

/-! The vanishing criterion, including the strict obstruction at exponent one. -/

open Filter Topology
noncomputable section
namespace KAM.I.Envelope

variable {K : ℕ → ℝ} {n q N : ℕ} {δ t B : ℝ}

theorem Weight.low (h : Weight K) (ht : 0 < t) (hb : H n K q ≤ B)
    (hq : q ≤ N) (δ : ℝ) : H n K q * cut t q ≤ (B * N * t^(1-δ)) * t^δ := by
  have hp := (h.derived n).nonneg q
  have hB := hp.trans hb
  calc
    _ ≤ B * (t * N) := by
      apply mul_le_mul hb _ (cut_nonneg ht.le _) hB
      exact (cut_le_mul t _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hq) ht.le)
    _ = _ := by
      rw [mul_assoc (B * (N:ℝ)), ← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
      ring

theorem Weight.rate_of_tails (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (h0 : 0 ≤ δ) (h1 : δ < 1) (hz : Tendsto (Z n K δ) atTop (𝓝 0)) :
    Tendsto (rate n K δ) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨B,hB⟩ := hb
  have hp : Tendsto (fun t : ℝ => B * N * t^(1-δ)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht.rpow_const_nhds_zero (sub_pos.mpr h1)).const_mul (B * (N:ℝ))
  filter_upwards [self_mem_nhdsWithin, hp.eventually (gt_mem_nhds (half_pos hε))] with t ht hsmall
  have ht' : 0 < t := ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.rate_nonneg ⟨B,hB⟩ ht' δ)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos ht' δ)).mpr
  apply ciSup_le
  intro q
  rcases le_total N q with hq | hq
  · exact h.high ht' h0 h1.le (hN q hq).le
  · exact (h.low ht' (hB (Set.mem_range_self q)) hq δ).trans
      (mul_le_mul_of_nonneg_right (le_of_lt hsmall) (by positivity))

theorem Weight.tails_of_rate (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (hr : Tendsto (rate n K δ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (Z n K δ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hr.comp inv_nat_to_right) (Eventually.of_forall (h.Z_nonneg n δ)) ?_
  exact (eventually_gt_atTop 0).mono fun q hq => h.test_inv hb δ hq

theorem Weight.vanishing_iff (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (h0 : 0 ≤ δ) (h1 : δ < 1) :
    Tendsto (rate n K δ) (𝓝[>] 0) (𝓝 0) ↔ Tendsto (Z n K δ) atTop (𝓝 0) :=
  ⟨h.tails_of_rate hb, h.rate_of_tails hb h0 h1⟩

theorem Weight.D_zero_iff (h : Weight K) (hb : BddAbove (Set.range (H n K))) :
    Tendsto (D n K) (𝓝[>] 0) (𝓝 0) ↔ Tendsto (H n K) atTop (𝓝 0) := by
  have h₁ : rate n K 0 = D n K := by funext t; simp [rate]
  have h₂ : Z n K 0 = H n K := by funext q; simp [Z]
  rw [← h₁, ← h₂]
  exact h.vanishing_iff hb (le_refl (0:ℝ)) zero_lt_one

theorem Weight.endpoint (h : Weight K) (hb : BddAbove (Set.range (H n K)))
    (hk : 0 < K 1) : ¬ Tendsto (rate n K 1) (𝓝[>] 0) (𝓝 0) := by
  intro hr
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, K 1 ≤ rate n K 1 t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    apply (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 1)).mpr
    simpa [cut, H, min_eq_right ht.2.le] using h.le_D (t := t) hb 1
  exact hk.not_ge (ge_of_tendsto hr e)

end KAM.I.Envelope
