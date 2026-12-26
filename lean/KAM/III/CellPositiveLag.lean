import KAM.III.CellLag

/-! The diagonal and the positively oriented correlations suffice for the whole first average. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


variable {S T : Finset ℤ} {A : ℤ → ℝ → ℂ}

theorem lag_count (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) (he : ∀ i, f (-i) = f i) (D : ℕ) :
    (∑ k ∈ range D, ∑ l ∈ range D, f ((k:ℤ)-l)) ≤
      D*(2*∑ j ∈ range D, f j) := by
  classical
  have hx (C : ℝ) : (D:ℝ)*C = ∑ _ ∈ range D, C := by simp [nsmul_eq_mul]
  rw [hx]
  refine sum_le_sum ?_
  intro k hk
  let M := (range D).filter fun l => l ≤ k
  let N := (range D).filter fun l => ¬l ≤ k
  have h₁ : ∑ l ∈ M, f ((k:ℤ)-l) ≤ ∑ j ∈ range D, f j := by
    have hsub : M.image (fun l => k-l) ⊆ range D := by
      intro i hi
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le ..) (mem_range.mp hk))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (f:=fun j : ℕ => f j) (fun _ _ _ => hf _))
    rw [sum_image]
    · exact sum_le_sum fun l hl => by rw [Nat.cast_sub (mem_filter.mp hl).2]
    intro i hi j hj hij
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    dsimp at hij
    omega
  have h₂ : ∑ l ∈ N, f ((k:ℤ)-l) ≤ ∑ j ∈ range D, f j := by
    have hsub : N.image (fun l => l-k) ⊆ range D := by
      intro i hi
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le ..) (mem_range.mp (mem_filter.mp hl).1))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (f:=fun j : ℕ => f j) (fun _ _ _ => hf _))
    rw [sum_image]
    · refine sum_le_sum fun l hl => ?_
      have hh := (mem_filter.mp hl).2
      rw [Nat.cast_sub (by omega : k ≤ l),← he ((k:ℤ)-l),neg_sub]
    intro i hi j hj hij
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    dsimp at hij
    omega
  rw [two_mul,← sum_filter_add_sum_filter_not _ (fun l : ℕ => l ≤ k)]
  exact add_le_add h₁ h₂

theorem first_average (hd : 0 ≤ d) (hD : 0 < D) (ha : ∀ i, Field (A i))
    (hs : ∀ i ∉ S, ∀ x, A i x = 0)
    (hT : ∀ k ∈ range D, S.map (shiftEmbedding k) ⊆ T) :
    (∫ x in (0:ℝ)..d, ‖∑ j ∈ S, A j x‖^2) ≤
      (2*T.card:ℝ)*((∑ j ∈ range D, ‖signed d S A j‖)/D) := by
  have h₂ := lag_count (fun i => ‖signed d S A i‖) (fun _ => norm_nonneg _)
    (fun i => by rw [signed_symm hd hs,Complex.norm_conj]) D
  have h := (integrated_cauchy hd ha hs hT).trans
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  refine h.trans_eq ?_
  field_simp

end KAM.III.Cells
