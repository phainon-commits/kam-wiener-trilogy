import KAM.III.VariationGrid
import KAM.III.SignedGridAbel

noncomputable section
namespace KAM.III
open Finset Set

def interleaveGrid (u z : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if j/2 < n then if j%2=0 then u (j/2) else z (j/2) else u n

theorem interleaveGrid_mono {u z : ℕ → ℝ} {n : ℕ} (hu : Monotone u)
    (hz : ∀ i < n, z i ∈ Icc (u i) (u (i+1))) :
    Monotone (interleaveGrid u z n) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold interleaveGrid
  by_cases h₁ : j/2<n <;> by_cases h₂ : (j+1)/2<n
  · rw [if_pos h₁,if_pos h₂]
    by_cases he : j%2=0
    · rw [if_pos he,if_neg (show (j+1)%2≠0 by omega),show (j+1)/2=j/2 by omega]
      exact (hz _ h₁).1
    · rw [if_neg he,if_pos (show (j+1)%2=0 by omega),show (j+1)/2=j/2+1 by omega]
      exact (hz _ h₁).2
  · rw [if_pos h₁,if_neg h₂]
    split
    · exact hu (by omega)
    · exact (hz _ h₁).2.trans (hu (by omega))
  · omega
  · rw [if_neg h₁,if_neg h₂]

theorem interleaveGrid_mem {u z : ℕ → ℝ} {n : ℕ} {l r : ℝ}
    (hu : ∀ i ≤ n, u i ∈ Icc l r) (hz : ∀ i < n, z i ∈ Icc (u i) (u (i+1)))
    (j : ℕ) : interleaveGrid u z n j ∈ Icc l r := by
  unfold interleaveGrid
  split
  · rename_i h
    split
    · exact hu _ h.le
    · obtain ⟨hl,hh⟩ := hz _ h
      exact ⟨(hu _ h.le).1.trans hl,hh.trans (hu _ h).2⟩
  · exact hu n le_rfl

def supportExit (a : ℕ → ℂ) (u : ℕ → ℝ) (w : ℝ → ℝ) (i : ℕ) : Prop :=
  a i ≠ 0 ∧ ∃ x ∈ Icc (u i) (u (i+1)), w x=0

theorem supportExit_charge (a : ℕ → ℂ) (u : ℕ → ℝ) (w : ℝ → ℝ) (n : ℕ)
    {l r C : ℝ} (hu : Monotone u) (hB : ∀ i ≤ n, u i ∈ Icc l r)
    (hOne : ∀ i < n, a i ≠ 0 → w (u i)=1)
    (hVar : ∀ (k : ℕ) (x : ℕ → ℝ), Monotone x → (∀ i, x i ∈ Icc l r) →
      partitionVariation w k x ≤ C) :
    (((range n).filter (fun i => @decide (supportExit a u w i) (Classical.propDecidable _))).card:ℝ) ≤ C := by
  classical
  let z (i : ℕ) : ℝ := if h : supportExit a u w i then Classical.choose h.2 else u i
  have hz (i : ℕ) (hi : i < n) : z i ∈ Icc (u i) (u (i+1)) := by
    unfold z
    split
    · rename_i h
      exact (Classical.choose_spec h.2).1
    · exact ⟨le_rfl,hu (Nat.le_succ _)⟩
  let v := interleaveGrid u z n
  have hv := hVar (2*n) v (interleaveGrid_mono hu hz) (interleaveGrid_mem hB hz)
  let s := (range n).filter fun i => supportExit a u w i
  let t := s.image (fun i => 2*i)
  have ht : t ⊆ range (2*n) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hh := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  have hunit (i : ℕ) (hi : i ∈ s) : |w (v (2*i+1))-w (v (2*i))| = 1 := by
    have h := (mem_filter.mp hi).2
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have h₁ : v (2*i)=u i := by
      dsimp [v,interleaveGrid]
      rw [show 2*i/2=i by omega,if_pos hi',show 2*i%2=0 by omega,if_pos rfl]
    have h₂ : v (2*i+1)=z i := by
      dsimp [v,interleaveGrid]
      rw [show (2*i+1)/2=i by omega,if_pos hi',if_neg (show (2*i+1)%2≠0 by omega)]
    rw [h₁,h₂,hOne i hi' h.1,show w (z i)=0 from by
      simp only [z,dif_pos h]
      exact (Classical.choose_spec h.2).2]
    norm_num
  have hsum : (s.card:ℝ) = ∑ j ∈ t, |w (v (j+1))-w (v j)| := by
    rw [sum_image (show ∀ i ∈ s, ∀ j ∈ s, 2*i=2*j → i=j from fun i _ j _ h => by omega)]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_congr rfl (fun i hi => hunit i hi)).symm
  have hcard : ((range n).filter (fun i => @decide (supportExit a u w i) (Classical.propDecidable _))).card =
      s.card := by
    congr 1
    ext i
    simp only [s,mem_filter,decide_eq_true_eq]
  rw [hcard,hsum]
  exact (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _)).trans hv

end KAM.III
