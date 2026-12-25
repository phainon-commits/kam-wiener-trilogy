import KAM.I.LiftLimit
import KAM.I.FluxNewton
import KAM.I.Flux

/-! A convergence criterion for Newton iterates with shrinking widths. -/
namespace KAM.I.Flux
open Filter Topology

/-- The hypothesis on increments uses an independent loss v, so the same
criterion applies to either choice of displacement estimate. -/
theorem newton_limit {F : ℝ → ℝ} {H : ℕ → ℝ → ℝ} {ω C R v A : ℝ} {X : ℕ → ℝ}
    (hF : Continuous F) (ct : ∀ n, Continuous (H n))
    (hd : ∀ n x, H n (x + 1) = H n x + 1)
    (hm : ∀ n, (∫ x in (0:ℝ)..1, H n x - x) = 0)
    (hc : 0 ≤ C) (hr : 1 ≤ R) (hx : ∀ n, 0 ≤ X n)
    (hstep : ∀ n, X (n+1) ≤ C * R^n * (X n)^2)
    (hsmall : C * R * X 0 ≤ 1/2) (hv : 0 ≤ v) (hA : 0 ≤ A)
    (he : ∀ n x, ‖defect ω F (H n) x‖ ≤ X n)
    (hi : ∀ n x, ‖H (n+1) x - H n x‖ ≤ A * (v^n * X n)) :
    ∃ h, LiftSolution ω F h ∧ TendstoUniformly H h atTop ∧
      ∀ x, ‖h x - H 0 x‖ ≤ A * (X 0 * ∑' n, envelope v n) := by
  obtain ⟨hs, hb⟩ := weighted_defects hc hr hx hstep hsmall hv
  have ht : Summable X := by
    simpa using (weighted_defects hc hr hx hstep hsmall (v := 1) zero_le_one).1
  obtain ⟨h, hu⟩ := uniform_limit_of_increments (hs.mul_left A) hi
  have hl (x : ℝ) : Tendsto (fun n => H n x) atTop (𝓝 (h x)) := hu.tendsto_at x
  refine ⟨h, ⟨hu.continuous (Frequently.of_forall ct), ?_, ?_, limit_mean hu ct hm⟩, hu, ?_⟩
  · intro x
    exact tendsto_nhds_unique (hl (x+1)) (((hl x).add_const 1).congr (fun n => (hd n x).symm))
  · intro x
    have ht₀ : Tendsto (fun n => defect ω F (H n) x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => he n x) ht.tendsto_atTop_zero
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((((hl (x+ω)).add (hl (x-ω))).sub ((hl x).const_mul 2)).sub
        ((hF.tendsto (h x)).comp (hl x))) ht₀)
  intro x
  apply le_of_tendsto ((hl x).sub_const (H 0 x)).norm
  refine Eventually.of_forall fun n => ?_
  change ‖H n x - H 0 x‖ ≤ _
  rw [← Finset.sum_range_sub (fun i => H i x) n]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖H (i+1) x - H i x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, A * (v^i * X i) := Finset.sum_le_sum fun i _ => hi i x
    _ ≤ ∑' i, A * (v^i * X i) := (hs.mul_left A).sum_le_tsum _ fun i _ =>
      mul_nonneg hA (mul_nonneg (pow_nonneg hv i) (hx i))
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hb hA

end KAM.I.Flux
