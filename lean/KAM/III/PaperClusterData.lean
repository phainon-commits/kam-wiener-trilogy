import KAM.III.ProfileClusterPhysical
import KAM.III.SharpTransition
import KAM.III.PaperGolden
import KAM.II.PrefixTheorem

/-! Joining the physical upper and lower estimates at one common radius. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II Set Filter Topology

variable {ω : ℝ} {hw : Irrational ω}

theorem physical_cluster_inputs (h : SparsePairs hw) (hc : CentralThin h) :
    ∃ Creg t₀ A : ℝ, ∃ j₀ : ℕ, Shell.Regime ω 2 1 Creg r ∧
      0 < t₀ ∧ t₀ ≤ Shell.small 2 Creg r ∧ 0 ≤ A ∧
      ∀ j ≥ j₀, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j →
      ∀ t, 0 < t → t ≤ t₀ →
      ClusterInputs ω (h.P j) (h.Q j) N t
        (A*clusterLinearError (h.P j) N) (A*clusterNonlinearError (h.P j) N) := by
  obtain ⟨Creg,_,_,hreg⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1) r
  have reg := hreg h.data
  obtain ⟨t₀,U,ht₀,ht₁,ht₂,hU,hc'⟩ := Sharp.upper_of_central h reg hc
  obtain ⟨A,hA,j₀,hj⟩ := cluster_inputs_of_column_upper h reg ht₁ ht₂ hU hc'
  exact ⟨Creg,t₀,A,j₀,reg,ht₀,ht₂,hA,hj⟩

theorem cluster_of_central (h : SparsePairs hw) (hc : CentralThin h) :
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
      atTop (𝓝 (K/W))) := by
  obtain ⟨Creg,t₀,A,j₀,reg,ht,ht',hA,hi⟩ := physical_cluster_inputs h hc
  obtain ⟨hr,hc₁,hc₂,hc₃,hc₄,hc₅⟩ := thm_cluster_from_rows_and_tests h reg j₀ ht ht' hA hi
  obtain ⟨hJ,hL,_⟩ := thm_cluster_crossover_from_rows_and_tests h reg j₀ ht ht' hA hi
  exact ⟨t₀,A,j₀,ht,hA,hr,hc₁,hc₂,hc₃,hc₄,hc₅,hJ,hL⟩

end KAM.III.Profile
