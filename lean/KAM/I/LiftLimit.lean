import KAM.I.Lift
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Passage from summably close finite lifts to the real solution. -/

open Filter Topology

namespace KAM.I

theorem uniform_limit_of_increments {H : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (hs : Summable b) (hi : ∀ n x, ‖H (n+1) x - H n x‖ ≤ b n) :
    ∃ h, TendstoUniformly H h atTop := by
  let u := fun n x => H (n+1) x - H n x
  have ht := tendstoUniformly_tsum_nat (f := u) hs hi
  refine ⟨fun x => H 0 x + ∑' n, u n x, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε] with n hn x
  have eq : ∑ i ∈ Finset.range n, u i x = H n x - H 0 x :=
    Finset.sum_range_sub (fun i => H i x) n
  have hnx := hn x
  rw [eq, Real.dist_eq] at hnx
  rw [Real.dist_eq, show H 0 x + (∑' i, u i x) - H n x =
    (∑' i, u i x) - (H n x - H 0 x) by ring]
  exact hnx

theorem limit_mean {H : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    (hu : TendstoUniformly H h atTop) (hc : ∀ n, Continuous (H n))
    (hm : ∀ n, (∫ x in (0:ℝ)..1, H n x - x) = 0) :
    (∫ x in (0:ℝ)..1, h x - x) = 0 := by
  have hh : Continuous h := hu.continuous (Frequently.of_forall hc)
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hu ε he).exists
  have h₀ : Continuous (fun x => h x - x) := hh.sub continuous_id
  have h₁ : Continuous (fun x => H n x - x) := (hc n).sub continuous_id
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := ε) (f := fun x => h x - x - (H n x - x))
    (fun x _ => by simpa [dist_eq_norm] using (hn x).le)
  rw [intervalIntegral.integral_sub (h₀.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
    hm n, sub_zero] at h₂
  simpa using h₂

theorem existence_of_shells {ω c : ℝ} {F : ℝ → ℝ} {G H : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (hF : Continuous F) (hG : TendstoUniformly G F atTop)
    (hsol : ∀ n, LiftSolution ω (G n) (H n))
    (hs : Summable b) (hi : ∀ n x, ‖H (n+1) x - H n x‖ ≤ b n)
    (hc : 0 < c) (hl : ∀ n x y, x < y → c * (y-x) ≤ H n y - H n x) :
    ∃ h, LiftSolution ω F h ∧ StrictMono h ∧ TendstoUniformly H h atTop := by
  obtain ⟨h, hu⟩ := uniform_limit_of_increments hs hi
  have ct := fun n => (hsol n).cont
  have ht (x : ℝ) : Tendsto (fun n => H n x) atTop (𝓝 (h x)) := hu.tendsto_at x
  refine ⟨h, ⟨hu.continuous (Frequently.of_forall ct), ?_, ?_, limit_mean hu ct
    (fun n => (hsol n).mean)⟩, ?_, hu⟩
  · intro x
    exact tendsto_nhds_unique (ht (x+1)) (((ht x).add_const 1).congr
      (fun n => ((hsol n).degree x).symm))
  · intro x
    have hf : Tendsto (fun n => G n (H n x)) atTop (𝓝 (F (h x))) := by
      have hfx := (hF.tendsto (h x)).comp (ht x)
      refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [Metric.tendstoUniformly_iff.mp hG (ε/2) (half_pos he),
        Metric.tendsto_nhds.mp hfx (ε/2) (half_pos he)] with n hn hn'
      change dist (F (H n x)) (F (h x)) < _ at hn'
      linarith [dist_triangle (G n (H n x)) (F (H n x)) (F (h x)),
        dist_comm (G n (H n x)) (F (H n x)), hn (H n x)]
    exact tendsto_nhds_unique (((ht (x+ω)).add (ht (x-ω))).sub ((ht x).const_mul 2))
      (hf.congr (fun n => ((hsol n).eqn x).symm))
  · intro x y hxy
    have hh := ge_of_tendsto ((ht y).sub (ht x)) (Eventually.of_forall fun n => hl n x y hxy)
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos hc (sub_pos.mpr hxy)) hh)

end KAM.I
