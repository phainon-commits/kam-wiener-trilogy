import KAM.III.FineActual
import KAM.III.LedgerAll

/-! Relate the uniform ordered-variation bound to the actual parameter cells. -/
noncomputable section
namespace KAM.III
open Set

theorem fine_ranges {z : Ledger.Point} (hz : Ledger.Domain z) :
    z.mu/100000 ∈ Icc (0:ℝ) 0.25 ∧ z.beta/100000 ∈ Icc (0:ℝ) 2 ∧
      cutoffExponent (z.beta/100000) (z.mu/100000) ∈ Icc (0.27:ℝ) 0.47 := by
  have h := Ledger.all_bounds hz
  have he : cutoffExponent (z.beta/100000) (z.mu/100000) = z.chi/100000 := by
    unfold cutoffExponent Ledger.Point.chi
    ring
  rw [he]
  exact ⟨⟨by linarith [h.mu.1],by linarith [h.mu.2]⟩,
    ⟨by linarith [h.beta.1],by linarith [h.beta.2]⟩,
    ⟨by linarith [h.chi.1],by linarith [h.chi.2]⟩⟩

theorem fine_geometry_of_cell {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (j : ℕ) {z : Ledger.Point} (hz : Ledger.Domain z)
    {δ ψ₁ ψ₂ : ℝ} (hδ : (h.U (j+1):ℝ)*δ/(h.P (j+1):ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2) :
    FineGeometry (h.P (j+1)) (h.U (j+1)) (z.mu/100000) δ ψ₁ ψ₂ := by
  have h₁ := Slow.half_scale h (j+1)
  rw [show (1/2:ℝ) = 0.5 by norm_num] at h₁
  exact ⟨Nat.one_le_cast.mpr (SparsePairs.den_pos hw _),h₁.2,h₁.1,
    (fine_ranges hz).1.1,(fine_ranges hz).1.2,hδ.1,hδ.2,hleft,hright⟩

def totalOn (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup {t | ∃ (n : ℕ) (u : ℕ → ℝ), Monotone u ∧ (∀ i, u i ∈ Icc a b) ∧
    partitionVariation f n u = t}

theorem totalOn_le {a b B : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (h : ∀ (n : ℕ) (u : ℕ → ℝ), Monotone u → (∀ i, u i ∈ Icc a b) → partitionVariation f n u ≤ B) :
    totalOn f a b ≤ B := by
  apply csSup_le
  · exact ⟨_,0,fun _ => a,monotone_const,fun _ => ⟨le_rfl,hab⟩,rfl⟩
  · rintro t ⟨n,u,hu,hi,rfl⟩
    exact h n u hu hi

theorem grid_variation {a b B : ℝ} (f : ℝ → ℝ)
    (h : ∀ (n : ℕ) (u : ℕ → ℝ), Monotone u → (∀ i, u i ∈ Icc a b) → partitionVariation f n u ≤ B)
    {x s : ℝ} {n : ℕ} (hs : 0 ≤ s) (ha : a ≤ x) (hb : x+n*s ≤ b) :
    partitionVariation f n (fun i => x+i*s) ≤ B := by
  let v : ℕ → ℝ := fun i => x+(min i n:ℕ)*s
  have hv : Monotone v := by
    intro i j hij
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (min_le_min hij le_rfl)) hs) _
  have hi (i : ℕ) : v i ∈ Icc a b :=
    ⟨ha.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs)),
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right i n)) hs) x).trans hb⟩
  refine le_trans ?_ (h n v hv hi)
  unfold partitionVariation
  apply Finset.sum_le_sum
  intro i hi
  have hh := Finset.mem_range.mp hi
  unfold v
  rw [min_eq_left hh,min_eq_left hh.le]

end KAM.III
