import KAM.Supplement.JumpOffset
import KAM.Supplement.DelayedLinear

/-! The linear benchmark for the full sequence of pairs. -/
noncomputable section
namespace KAM.III.WidePairs

open KAM.I KAM.I.Strip KAM.II KAM.III.Profile KAM.Supplement Filter Topology

variable {ω : ℝ} {hw : Irrational ω} (h : WidePairs hw)

theorem sparse_Q_scale :
    Tendsto (fun j => (h.Q j:ℝ)/(h.P j:ℝ)^(1.72:ℝ)) atTop (𝓝 1) := by
  obtain ⟨n,k,hk⟩ := h.exists_ready
  have hs : Tendsto (fun j => (k.toWidePairs.Q j:ℝ)/(k.toWidePairs.P j:ℝ)^(1.72:ℝ))
      atTop (𝓝 1) := k.sparse_Q_scale
  rw [hk] at hs
  exact (drop_tendsto_iff n _ _).mp hs

theorem delayed_linear_comparison :
    Tendsto (fun j => 4*Real.pi^2*rho ω r (cut (h.P j))/(h.Q j:ℝ)^(2-r) -
      max W (h.delayRatio j)) atTop (𝓝 0) := by
  obtain ⟨n,k,hk⟩ := h.exists_ready
  have hs : Tendsto (fun j =>
      4*Real.pi^2*rho ω r (cut (k.toWidePairs.P j))/(k.toWidePairs.Q j:ℝ)^(2-r) -
      max W (k.toWidePairs.delayRatio j)) atTop (𝓝 0) := k.delayed_linear_comparison
  rw [hk, show (h.drop n).delayRatio = fun j => h.delayRatio (j+n) from
    funext (h.drop_delayRatio n)] at hs
  exact (drop_tendsto_iff n _ _).mp hs

end KAM.III.WidePairs
