import KAM.II.ContinuityStrong
import KAM.II.ContinuityRisk
import KAM.II.ContinuityNecessary

/-! Paper II, continuity proposition. One common threshold for every assertion. -/
noncomputable section
namespace KAM.II
open KAM.I Shell Filter Topology
open Wiener (X)
variable {ω τ γ r s : ℝ}

theorem prop_cont (a : Assumptions ω τ γ r s) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ →
      ContinuousOn (actual ω r s) (Metric.closedBall 0 T) ∧
      (∀ ok : X → Prop, ok 0 →
        (Tendsto (Strip.K ω (r-s)) atTop (𝓝 0) ↔
          VanishingRisk (fun N => actualB ω r s N ok) T) ∧
        (Tendsto (Strip.K ω (r-s)) atTop (𝓝 0) ↔
          VanishingRisk (fun N => actualJ ω r s N ok) T)) ∧
      (Tendsto (Strip.K ω (r-s)) atTop (𝓝 0) ↔
        UniformContinuousOn (actual ω r s) (Metric.closedBall 0 T)) ∧
      (Tendsto (Strip.K ω (r-s)) atTop (𝓝 0) ↔
        IsCompact (closure (actual ω r s '' Metric.closedBall 0 T))) := by
  obtain ⟨C,h⟩ := available a.divisor a.pos a.regular
  refine ⟨small τ C r,small_pos τ h.positive r,?_⟩
  intro T hT hs
  refine ⟨actual_continuousOn a h hs,?_,⟨fun hk => (kernel_control a h hT hs hk).uniform,
    fun hu => (uniform_rows hu).kernel a h hT⟩,⟨fun hk => (kernel_control a h hT hs hk).compact,
    fun hc => (compact_rows hc).kernel a h hT⟩⟩
  intro ok ho
  exact ⟨⟨kernel_to_B a h hs ho,(J_to_kernel a h hT hs ho) ∘ (B_to_J a h hs ho)⟩,
    ⟨(B_to_J a h hs ho) ∘ (kernel_to_B a h hs ho),J_to_kernel a h hT hs ho⟩⟩

end KAM.II
