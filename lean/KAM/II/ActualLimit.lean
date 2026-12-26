import KAM.II.ActualTail

/-! Convergence for all integer cutoffs. No decay of the kernel is used. -/
noncomputable section
namespace KAM.II
open KAM.I Shell Filter Topology
open Wiener (X proj)
variable {ω τ γ C r s t V z : ℝ} {f : X}

theorem Assumptions.major (a : Assumptions ω τ γ r s) :
    Strip.TwoMajorant ω (r-s) (r-s) ((γ⁻¹)^2) 1 := by
  intro k hk
  have hj := a.kernel_le k
  rw [Strip.K_ratio] at hj
  have hh : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ((div_le_iff₀ (Real.rpow_pos_of_pos hh _)).mp hj).trans ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

theorem actual_bound (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ small τ C r) (hf : ‖f‖ ≤ t) :
    ‖actual ω r s f‖ ≤ shellCost r s * (γ⁻¹)^2 * ‖f‖ := by
  have hp := a.pos
  have hb := actual_tail a h ht hs hf (by positivity) zero_lt_one a.major 0 (by simp [level])
  simpa [Fit.pref,actual_zero a.irr] using hb

theorem actual_bounded (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ small τ C r) :
    ∃ R, ∀ f : X, ‖f‖ ≤ t → ‖actual ω r s f‖ ≤ R :=
  ⟨shellCost r s * (γ⁻¹)^2 * t,fun _ hf => (actual_bound a h ht hs hf).trans
    (mul_le_mul_of_nonneg_left hf (mul_nonneg (shellCost_pos _ _).le (sq_nonneg _)))⟩

theorem actual_integer (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ small τ C r) (hf : ‖f‖ ≤ t)
    (hv : 0 < V) (hz : 0 < z) (hm : Strip.TwoMajorant ω (r-s) (r-s) V z)
    (n : ℕ) (hn : 1 ≤ z * level (n+1)) {j : ℕ} (hj : Fit.size n ≤ j) :
    ‖actual ω r s (proj j f) - actual ω r s f‖ ≤
      2 * (shellCost r s * V * (‖f‖ - ‖Fit.pref (n+1) f‖)) := by
  have hb := actual_tail a h ht hs hf hv hz hm (n+1) hn
  have hb' := actual_tail a h ht hs ((Wiener.proj_norm j f).trans hf) hv hz hm (n+1) hn
  rw [show Fit.pref (n+1) (proj j f) = Fit.pref (n+1) f from Fit.nested hj f] at hb'
  have hi := hb'.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (Wiener.proj_norm j f) le_rfl) (mul_nonneg (shellCost_pos _ _).le hv.le))
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (actual ω r s (Fit.pref (n+1) f)) _).trans
    (add_le_add hi ?_)
  rw [norm_sub_rev]
  exact hb

theorem actual_limit (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ small τ C r) (hf : ‖f‖ ≤ t) :
    Tendsto (fun j => actual ω r s (proj j f)) atTop (𝓝 (actual ω r s f)) := by
  have hp := a.pos
  have hl : Tendsto (fun n => 2 * (shellCost r s * (γ⁻¹)^2 *
      (‖f‖ - ‖Fit.pref (n+1) f‖))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (((Fit.pref_limit f).norm.const_sub ‖f‖).const_mul
      (shellCost r s * (γ⁻¹)^2)).const_mul 2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (Fit.size n)] with j hj
  rw [dist_eq_norm]
  exact (actual_integer a h ht hs hf (by positivity) zero_lt_one a.major n
    (by rw [one_mul]; exact level_ge _) hj).trans_lt hn

end KAM.II
