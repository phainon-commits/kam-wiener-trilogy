import KAM.III.ProfileClusterAsymptotic
import KAM.III.ProfileClusterContinuity
import KAM.III.ProfileCertificateActual
import KAM.III.PairDivisors

/-! The exact cluster conclusion from the remaining row and realization estimates. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.II Set Filter
open Wiener (X proj)
open scoped Topology

structure ClusterInputs (ω P Q : ℝ) (N : ℕ) (t e₀ e₁ : ℝ) : Prop where
  rowUpper : ∀ q : ℕ, N < q →
    4*Real.pi^2*Strip.K ω r q ≤ clusterLambda P Q N W*(1+e₀)
  rowLower : ∃ q : ℕ, N < q ∧
    clusterLambda P Q N W*(1-e₀) ≤ 4*Real.pi^2*Strip.K ω r q
  column : ∀ (i : Hidden N) (x : X), ‖x‖ ≤ t → proj i.L x = x →
    4*Real.pi^2*(t-‖proj N x‖)*‖Hidden.v ω r 0 x i‖ ≤
      t*clusterLambda P Q N (C (clusterBudget P Q t))*(1+e₁)
  realization : ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f = proj N g ∧
    2*(t*clusterLambda P Q N (C (clusterBudget P Q t)))*(1-e₁) ≤
      4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖

theorem thm_cluster_from_rows_and_tests {ω Creg t₀ A : ℝ} {hw : Irrational ω}
    (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 Creg r) (j₀ : ℕ)
    (_ht₀ : 0 < t₀) (ht₀' : t₀ ≤ Shell.small 2 Creg r) (hA : 0 ≤ A)
    (hinputs : ∀ j ≥ j₀, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j →
      ∀ t, 0 < t → t ≤ t₀ →
      ClusterInputs ω (h.P j) (h.Q j) N t
        (A*clusterLinearError (h.P j) N) (A*clusterNonlinearError (h.P j) N)) :
    (∀ j ≥ j₀, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j → ∀ t, 0 < t → t ≤ t₀ →
      let P : ℝ := h.P j
      let Q : ℝ := h.Q j
      let D := t*clusterLambda P Q N (C (clusterBudget P Q t))
      |4*Real.pi^2*rho ω r N/clusterLambda P Q N W-1| ≤ A*clusterLinearError P N ∧
      |4*Real.pi^2*actualJ ω r 0 N (fun _ => True) t/D-1| ≤ A*clusterNonlinearError P N ∧
      |4*Real.pi^2*actualB ω r 0 N (fun _ => True) t/D-1| ≤ A*clusterNonlinearError P N) ∧
    ContinuousOn C (Ici 0) ∧ MonotoneOn C (Ici 0) ∧ Tendsto C atTop (𝓝 K) ∧
    (∀ T ≥ 0, C T = W ↔ T ≤ 4*Real.pi*W/(w 0+w 2)) ∧ (1.05627 < K/W ∧ K/W < 1.05639) := by
  refine ⟨?_,profile_continuousOn,profile_monoOn,profile_tendsto_K,?_,?_⟩
  · intro j hj N hPN hNQ t ht hT
    let P : ℝ := h.P j
    let Q : ℝ := h.Q j
    have hP : 0 < P := by
      exact Nat.cast_pos.mpr (SparsePairs.den_pos hw (h.index j+1))
    have hQ : 0 < Q := by
      exact Nat.cast_pos.mpr (SparsePairs.den_pos hw (h.index j+2))
    have h₀ : 0 ≤ A*clusterLinearError P N := by unfold clusterLinearError; positivity
    have h₁ : 0 ≤ A*clusterNonlinearError P N := by unfold clusterNonlinearError; positivity
    have hb : BddAbove (Set.range (Strip.K ω r)) := by simpa using h.data.bdd
    have hi := hinputs j hj N hPN hNQ t ht hT
    exact ⟨cluster_linear_from_rows hP hQ h₀ hb hi.rowUpper hi.rowLower,
      cluster_nonlinear_from_tests h.data reg hP hQ ht (hT.trans ht₀') h₁ hi.column hi.realization⟩
  · intro T hT
    have hden : 0 < w 0+w 2 := add_pos (Certificate.phase_weight_pos _) (Certificate.phase_weight_pos _)
    have he : onset = 4*Real.pi*W/(w 0+w 2) := by
      unfold onset initialSlope
      field_simp [hden.ne']
      ring
    rw [← he]
    exact profile_onset_iff hT
  · have hb := Certificate.cluster_constant_interval.2.2
    exact ⟨(by norm_num : (1.05627:ℝ) < 1.0562731440295).trans hb.1,
      hb.2.trans (by norm_num)⟩

/-- The crossover conclusion with the same physical row and test inputs. -/
theorem thm_cluster_crossover_from_rows_and_tests {ω Creg t₀ A : ℝ} {hw : Irrational ω}
    (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 Creg r) (j₀ : ℕ)
    (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ Shell.small 2 Creg r) (hA : 0 ≤ A)
    (hinputs : ∀ j ≥ j₀, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j →
      ∀ t, 0 < t → t ≤ t₀ →
      ClusterInputs ω (h.P j) (h.Q j) N t
        (A*clusterLinearError (h.P j) N) (A*clusterNonlinearError (h.P j) N)) :
    (Tendsto (fun j => actualJ ω r 0 (crossoverK (h.P j)-1) (fun _ => True)
        (crossoverT (h.P j))/(h.P j:ℝ)^(-12953/2500:ℝ))
      atTop (𝓝 (K/(4*Real.pi^2)))) ∧
    (Tendsto (fun j => actualJ ω r 0 (crossoverK (h.P j)-1) (fun _ => True)
        (crossoverT (h.P j))/(crossoverT (h.P j)*rho ω r (crossoverK (h.P j)-1)))
      atTop (𝓝 (K/W))) ∧
    (1.05627 < K/W ∧ K/W < 1.05639) := by
  obtain ⟨hrs,_,_,_,_,hnum⟩ := thm_cluster_from_rows_and_tests h reg j₀ ht₀ ht₀' hA hinputs
  have ht : Tendsto (fun j => crossoverT (h.P j)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)).comp (Flow.p_top h)
  have hlate := ht.eventually (eventually_lt_nhds ht₀)
  have h := crossover_recovery_limits (A:=A) h (by
    filter_upwards [eventually_ge_atTop j₀,crossover_bracket h,hlate] with j hj hk ht
    let P : ℝ := h.P j
    let k := crossoverK P
    have hP : 0 < P := Nat.cast_pos.mpr (SparsePairs.den_pos hw (h.index j+1))
    have hk₀ : 0 < k := (SparsePairs.den_pos hw (h.index j+1)).trans hk.1
    have hk₁ : k-1+1=k := Nat.sub_add_cancel hk₀
    have ht₁ : 0 < crossoverT P := Real.rpow_pos_of_pos hP _
    have hs := hrs j hj (k-1) (by rw [hk₁]; exact hk.1) (by rw [hk₁]; exact hk.2) (crossoverT P) ht₁ ht.le
    have hcast : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast hk₁
    refine ⟨?_,?_⟩
    · simpa only [clusterLinearError,hcast] using hs.1
    · simpa only [clusterNonlinearError,hcast] using hs.2.1)
  exact ⟨h.1,h.2,hnum⟩

end KAM.III.Profile
