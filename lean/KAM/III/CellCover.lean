import KAM.III.CellPlan

/-! Covering a cell interval by consecutive blocks, including a possible empty last block. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}


theorem width_pos (hp : 1 ≤ (P:ℝ)) : 0 < width P :=
  Nat.floor_pos.mpr (Real.one_le_rpow hp (by norm_num))

theorem width_bound (hp : Large P) :
    (width P:ℝ) ≤ (P:ℝ)^(0.43:ℝ) ∧ (P:ℝ)^(0.43:ℝ) ≤ 2*width P := by
  refine ⟨Nat.floor_le (Real.rpow_nonneg hp.pos.le _),?_⟩
  have h₁ : (1:ℝ) ≤ width P := Nat.one_le_cast.mpr (width_pos hp.one)
  exact (Nat.lt_floor_add_one _).le.trans (by change (width P:ℝ)+1 ≤ _; linarith)

theorem stop_monotone (P U : ℕ) : Monotone (stop P U) :=
  fun _ _ h => min_le_min_left _ (Nat.mul_le_mul_right _ h)

theorem stop_bound (P U b : ℕ) : stop P U (b+1) ≤ stop P U b+width P := by
  simp only [stop,add_mul,one_mul]
  omega

theorem portion_subset (P U b : ℕ) : portion P U b ⊆ cells U := by
  intro n hn
  have h := mem_Ico.mp hn
  have hu : stop P U (b+1) ≤ U := min_le_left _ _
  exact mem_Ico.mpr (by omega)

theorem portion_card (P U b : ℕ) : (portion P U b).card ≤ width P := by
  rw [portion,Int.card_Ico]
  have h := stop_bound P U b
  omega

theorem expanded_card (P U b : ℕ) : (expanded P U b).card ≤ 2*width P := by
  rw [expanded,Int.card_Ico]
  have h := stop_bound P U b
  omega

theorem portion_disjoint {b c : ℕ} (h : b ≠ c) :
    Disjoint (portion P U b) (portion P U c) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  have hb := mem_Ico.mp hn
  have hc := mem_Ico.mp hn'
  rcases h.lt_or_gt with h|h
  · have := stop_monotone P U (show b+1 ≤ c from h)
    omega
  have := stop_monotone P U (show c+1 ≤ b from h)
  omega

theorem blocks_bound (s : Scale P U L l w) :
    ((blocks P U).card:ℝ) ≤ 3*(P:ℝ)^(0.07:ℝ) := by
  have hp := s.toLarge
  have ht := (width_bound hp).2
  have h₁ : ((U/width P:ℕ):ℝ) * (width P:ℝ) ≤ U := by
    exact_mod_cast Nat.div_mul_le_self U (width P)
  have h₂ : ((U/width P:ℕ):ℝ) ≤ 2*(P:ℝ)^(0.07:ℝ) := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hp.pos (0.43:ℝ))).mp
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm,mul_assoc 2 ((P:ℝ)^(0.07:ℝ)),← Real.rpow_add hp.pos,
      show (0.07:ℝ)+0.43=0.5 by norm_num]
    exact mul_le_mul_of_nonneg_left (h₁.trans s.mesh_hi) (by norm_num)
  rw [blocks,card_range,Nat.cast_add,Nat.cast_one]
  linarith [Real.one_le_rpow hp.one (by norm_num : (0:ℝ) ≤ 0.07)]

end KAM.III.Cells
