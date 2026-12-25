import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KAM.I.Coeff

/-- Bound for every momentum in a product of n labels of size at most M. -/
theorem momentum_le_size (ks : List ℤ) (M : ℤ)
    (h : ∀ k ∈ ks, |k| ≤ M) : |ks.sum| ≤ (ks.length : ℤ)*M := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hk := h k (by simp)
    have ht := ih (by
      intro v hv
      exact h v (by simp [hv]))
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ]
    exact (abs_add_le _ _).trans (by linarith)

/-- If the unmarked total momentum is smaller than half the size of the
marked label, every such shifted momentum remains at least half as large. -/
theorem marked_momentum_lower (k t M : ℤ) (hmark : |k| = M)
    (ht : 2*|t| ≤ M) : M ≤ 2*|k+t| := by
  have hi : |k| ≤ |k+t|+|t| := by
    calc
      |k| = |(k+t)+(-t)| := by rw [add_neg_cancel_right]
      _ ≤ |k+t|+|t| := by simpa using abs_add_le (k+t) (-t)
  omega

/-- One unmarked absolute frequency carries at least the average if their
total is large. The all-compact case is exactly the opposing inequality. -/
theorem unmarked_large (ks : List ℤ) (M : ℤ) (hM : 0 < M)
    (h : M ≤ 2*(ks.map abs).sum) :
    ∃ k ∈ ks, M ≤ 2*(ks.length : ℤ)*|k| := by
  have index_max (as : List ℤ) (ha : as ≠ []) :
      ∃ a ∈ as, ∀ b ∈ as, b ≤ a := by
    induction as with
    | nil => contradiction
    | cons a as ih =>
      by_cases ht : as = []
      · subst as
        exact ⟨a, by simp, by simp⟩
      · obtain ⟨d, hd, hb⟩ := ih ht
        refine ⟨max a d, ?_, ?_⟩
        · rw [max_def]
          split <;> simp_all
        · intro b hmem
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact le_max_left _ _
          · exact (hb b hmem).trans (le_max_right _ _)
  by_cases hnil : ks = []
  · subst ks
    simp only [List.map_nil, List.sum_nil, mul_zero] at h
    omega
  · obtain ⟨a, ha, hmax⟩ := index_max (ks.map abs) (by simpa using hnil)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have hsum : (ks.map abs).sum ≤ (ks.length : ℤ)*|k| := by
      have aux (vs : List ℤ) (bound : ∀ v ∈ vs, v ≤ |k|) :
          vs.sum ≤ (vs.length : ℤ)*|k| := by
        induction vs with
        | nil => simp
        | cons v vs ih =>
          have hh := bound v (by simp)
          have tt := ih (by intro x hx; exact bound x (by simp [hx]))
          simp only [List.sum_cons, List.length_cons, Nat.cast_succ]
          linarith
      simpa using aux (ks.map abs) hmax
    exact ⟨k, hk, by linarith⟩

/-- One derivative on a proper subblock still fits the parent exponent. -/
theorem derivative_exponent_room (τ : ℝ) {i j : ℕ} (h : i < j) :
    (2*τ + (i : ℝ)-1)+1 ≤ 2*τ + (j : ℝ)-1 := by
  have hcast : (i : ℝ)+1 ≤ (j : ℝ) := by
    exact_mod_cast (show i+1 ≤ j by omega)
  linarith

end KAM.I.Coeff
