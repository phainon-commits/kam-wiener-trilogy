import KAM.III.ProfileFlatRealization
import KAM.III.ProfileHighRealization

/-! Merging the two observed-force constructions in the exact cluster normalization. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Filter
open Wiener (X proj)

theorem merge_physical_realization {ω Creg t₀ A : ℝ} {hw : Irrational ω}
    (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 Creg r) (ht₀ : t₀ ≤ 1)
    (ht₀' : t₀ ≤ Shell.small 2 Creg r) (hA : 0 ≤ A)
    (hHigh : ∀ᶠ j in atTop, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j → ∀ t : ℝ,
      0 < t → t ≤ t₀ →
      let P : ℝ := h.P j
      let Q : ℝ := h.Q j
      let T := clusterBudget P Q t
      C T ≠ W → gain r P Q ((N:ℝ)+1) < C T*Q^(2-r) →
      ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f=proj N g ∧
        2*t*Q^(2-r)*(C T-A*P^(-c₀)) ≤
          4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ j in atTop, ∀ N : ℕ, h.P j ≤ N+1 → N+1 ≤ h.Q j → ∀ t : ℝ,
      0 < t → t ≤ t₀ →
      let P : ℝ := h.P j
      let Q : ℝ := h.Q j
      let T := clusterBudget P Q t
      ∃ f g : X, ‖f‖ ≤ t ∧ ‖g‖ ≤ t ∧ proj N f=proj N g ∧
        2*(t*clusterLambda P Q N (C T))*(1-E*clusterNonlinearError P N) ≤
          4*Real.pi^2*‖Shell.actual ω r 0 f-Shell.actual ω r 0 g‖ := by
  let B := flatRealizationError
  refine ⟨max B A,le_max_of_le_right hA,?_⟩
  filter_upwards [hHigh] with j hjH
  intro N hPN hNQ t ht hT
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let T := clusterBudget P Q t
  have hP : 0 < P := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hQ : 0 < Q := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hT₁ : 0 < T := by unfold T clusterBudget; positivity
  have hW : (1:ℝ) ≤ C T := by
    have := W_le_C hT₁.le
    linarith only [this,peak_lower]
  by_cases hflat : C T=W ∨ C T*Q^(2-r) ≤ gain r P Q ((N:ℝ)+1)
  · obtain ⟨f,g,hf,hg,hproj,hlo⟩ := flat_realization h reg j N hPN hNQ ht (hT.trans ht₀) (hT.trans ht₀') hflat
    refine ⟨f,g,hf,hg,hproj,?_⟩
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity [clusterLambda_pos hP hQ N (C T)])).trans hlo
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by unfold clusterNonlinearError; positivity)) _
  · push Not at hflat
    obtain ⟨f,g,hf,hg,hproj,hlo⟩ := hjH N hPN hNQ t ht hT hflat.1 hflat.2
    refine ⟨f,g,hf,hg,hproj,?_⟩
    have hE : A*P^(-c₀) ≤ C T*(max B A*clusterNonlinearError P N) := by
      have H : A*P^(-c₀) ≤ max B A*clusterNonlinearError P N := by
        have hAP : A*P^(-c₀) ≤ max B A*P^(-c₀) :=
          mul_le_mul_of_nonneg_right (le_max_right B A) (by positivity)
        refine hAP.trans ?_
        unfold clusterNonlinearError
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (le_max_of_le_right hA)
      exact H.trans (le_mul_of_one_le_left (by unfold clusterNonlinearError; positivity) hW)
    have hD := mul_le_mul_of_nonneg_left (sub_le_sub_left hE (C T))
      (show 0 ≤ 2*t*Q^(2-r) by positivity)
    unfold clusterLambda
    rw [max_eq_right hflat.2.le]
    exact (show _ ≤ _ by nlinarith only [hD]).trans hlo

end KAM.III.Profile
