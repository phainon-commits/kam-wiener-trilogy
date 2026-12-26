import KAM.III.ProfileCluster
import KAM.III.ProfileRealization
import KAM.III.ProfileLinearUpper

/-! The cluster input package with the true linear rows and true lower witnesses. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Filter
open Wiener (X proj)

theorem cluster_inputs_of_column_upper {ω Creg t₀ U : ℝ} {hw : Irrational ω}
    (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 Creg r)
    (ht₀ : t₀ ≤ 1) (ht₀' : t₀ ≤ Shell.small 2 Creg r) (_hU : 0 ≤ U)
    (hColumn : ∀ᶠ j in atTop, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j →
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
      let P : ℝ := h.P j
      let Q : ℝ := h.Q j
      let T := clusterBudget P Q t
      ∀ (i : Hidden N) (x : X), ‖x‖ ≤ t → proj i.L x=x →
        4*Real.pi^2*(t-‖proj N x‖)*‖Hidden.v ω r 0 x i‖ ≤
          t*clusterLambda P Q N (C T)*(1+U*clusterNonlinearError P N)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j →
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ClusterInputs ω (h.P j) (h.Q j) N t
        (E*clusterLinearError (h.P j) N) (E*clusterNonlinearError (h.P j) N) := by
  obtain ⟨R,hR,hReal⟩ := physical_cluster_realization h reg ht₀ ht₀'
  let E := max 8192 (max U R)
  have hE : 0 ≤ E := le_max_of_le_left (by norm_num)
  refine ⟨E,hE,?_⟩
  apply eventually_atTop.mp
  filter_upwards [linear_cluster_rows_eventually h,hColumn,hReal] with j hjR hjC hjL
  intro N hPN hNQ t ht ht'
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let T := clusterBudget P Q t
  have hp : 0 < P := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hq : 0 < Q := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hΛ := clusterLambda_pos hp hq N (C T)
  have hΛ₀ := clusterLambda_pos hp hq N W
  have hB : 8192*clusterLinearError P N ≤ E*clusterLinearError P N :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold clusterLinearError; positivity)
  have hU' : U*clusterNonlinearError P N ≤ E*clusterNonlinearError P N :=
    mul_le_mul_of_nonneg_right ((le_max_left U R).trans (le_max_right _ _))
      (by unfold clusterNonlinearError; positivity)
  have hR' : R*clusterNonlinearError P N ≤ E*clusterNonlinearError P N :=
    mul_le_mul_of_nonneg_right ((le_max_right U R).trans (le_max_right _ _))
      (by unfold clusterNonlinearError; positivity)
  obtain ⟨hupper,q,hq₁,hql⟩ := hjR N hNQ
  obtain ⟨f,g,hf,hg,hproj,hpair⟩ := hjL N hPN hNQ t ht ht'
  refine ⟨?_,⟨q,hq₁,?_⟩,?_,⟨f,g,hf,hg,hproj,?_⟩⟩
  · intro k hk
    exact (hupper k hk).trans (mul_le_mul_of_nonneg_left (add_le_add_right hB _) hΛ₀.le)
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hB _) hΛ₀.le).trans hql
  · intro i x hx hxp
    exact (hjC N hPN hNQ t ht ht' i x hx hxp).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hU' _) (mul_nonneg ht.le hΛ.le))
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hR' _) (by positivity)).trans hpair

end KAM.III.Profile
