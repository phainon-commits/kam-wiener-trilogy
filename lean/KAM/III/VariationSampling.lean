import KAM.III.VariationPieces
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Connecting the ordered finite sums to the standard total variation
of a function and to ordered cell-grid samples. -/
noncomputable section
namespace KAM.III
open Set Finset
open scoped ENNReal

theorem eVariationOn_le_from_partitions {f : ℝ → ℝ} {s : Set ℝ} {B : ℝ}
    (h : ∀ n : ℕ, ∀ u : ℕ → ℝ, Monotone u → (∀ i, u i ∈ s) →
      partitionVariation f n u ≤ B) :
    eVariationOn f s ≤ ENNReal.ofReal B := by
  apply iSup_le
  rintro ⟨n,u,hum,hus⟩
  simp only [edist_dist,Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h n u hum hus)

theorem partitionVariation_translate (f : ℝ → ℝ) (s : ℝ) (n : ℕ) (u : ℕ → ℝ) :
    partitionVariation (fun x => f (x+s)) n u =
      partitionVariation f n (fun i => u i+s) := rfl

theorem partitionVariation_grid {f : ℝ → ℝ} {s : Set ℝ} {B : ℝ} {n : ℕ}
    (h : ∀ u : ℕ → ℝ, Monotone u → (∀ i, u i ∈ s) → partitionVariation f n u ≤ B)
    {u : ℕ → ℝ} (hu : MonotoneOn u (Set.Iic n)) (hus : ∀ i ≤ n, u i ∈ s) :
    partitionVariation f n u ≤ B := by
  let v := fun i => u (min n i)
  have hv : Monotone v := fun i j hij =>
    hu (Set.mem_Iic.mpr (min_le_left n i)) (Set.mem_Iic.mpr (min_le_left n j)) (min_le_min le_rfl hij)
  have hm (i : ℕ) : v i ∈ s := hus _ (min_le_left _ _)
  have he : partitionVariation f n u = partitionVariation f n v := by
    unfold partitionVariation
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    have h₁ : i+1 ≤ n := by omega
    have h₂ : i ≤ n := by omega
    simp [v,min_eq_right h₁,min_eq_right h₂]
  rw [he]
  exact h v hv hm

end KAM.III


