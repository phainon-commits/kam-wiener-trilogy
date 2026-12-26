import KAM.III.PaperCentral
import KAM.III.PaperClusterData

/-! The leading constant, budget transition and crossover for the same sparse pairs. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II Set Filter Topology

variable {ω : ℝ} {hw : Irrational ω}

theorem thm_cluster (h : SparsePairs hw) :
    ∃ t₀ A : ℝ, ∃ j₀ : ℕ, 0 < t₀ ∧ 0 ≤ A ∧
    (∀ j ≥ j₀, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j → ∀ t, 0 < t → t ≤ t₀ →
      let P : ℝ := h.P j
      let Q : ℝ := h.Q j
      let D := t*clusterLambda P Q N (C (clusterBudget P Q t))
      |4*Real.pi^2*rho ω r N/clusterLambda P Q N W-1| ≤ A*clusterLinearError P N ∧
      |4*Real.pi^2*actualJ ω r 0 N (fun _ => True) t/D-1| ≤ A*clusterNonlinearError P N ∧
      |4*Real.pi^2*actualB ω r 0 N (fun _ => True) t/D-1| ≤ A*clusterNonlinearError P N) ∧
    ContinuousOn C (Ici 0) ∧ MonotoneOn C (Ici 0) ∧ Tendsto C atTop (𝓝 K) ∧
    (∀ T ≥ 0, C T = W ↔ T ≤ 4*Real.pi*W/(w 0+w 2)) ∧ (1.05627 < K/W ∧ K/W < 1.05639) ∧
    (Tendsto (fun j => actualJ ω r 0 (crossoverK (h.P j)-1) (fun _ => True)
        (crossoverT (h.P j))/(h.P j:ℝ)^(-12953/2500:ℝ))
      atTop (𝓝 (K/(4*Real.pi^2)))) ∧
    (Tendsto (fun j => actualJ ω r 0 (crossoverK (h.P j)-1) (fun _ => True)
        (crossoverT (h.P j))/(crossoverT (h.P j)*rho ω r (crossoverK (h.P j)-1)))
      atTop (𝓝 (K/W))) :=
  cluster_of_central h (lem_paper_central h).thin

theorem thm_cluster_crossover (h : SparsePairs hw) :
    (Tendsto (fun j => actualJ ω r 0 (crossoverK (h.P j)-1) (fun _ => True)
        (crossoverT (h.P j))/(h.P j:ℝ)^(-12953/2500:ℝ))
      atTop (𝓝 (K/(4*Real.pi^2)))) ∧
    (Tendsto (fun j => actualJ ω r 0 (crossoverK (h.P j)-1) (fun _ => True)
        (crossoverT (h.P j))/(crossoverT (h.P j)*rho ω r (crossoverK (h.P j)-1)))
      atTop (𝓝 (K/History.phi^4))) ∧
    (1.05627 < K/History.phi^4 ∧ K/History.phi^4 < 1.05639) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hnum,hJ,hL⟩ := thm_cluster h
  rw [← W_eq_phi]
  exact ⟨hJ,hL,hnum⟩

end KAM.III.Profile
