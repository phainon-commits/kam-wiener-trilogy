import KAM.III.CellSplit

/-! Summing all curvature levels with room to retain the stated central exponent. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {M E R K : ℝ} {A : ℝ → ℝ} {I : Arc U} {cls : ℤ → Fin 8} {i₀ : Fin 8}

open KAM.III.Positive
variable {H H₀ : ℝ → ℝ} {S : Finset ℤ}


def margin (P L : ℕ) := (1+(L:ℝ)/kStar P)*residualScale P

theorem base_margin (hp : Large P) (L : ℕ) : residualScale P ≤ margin P L := by
  have hy := div_nonneg (Nat.cast_nonneg (α:=ℝ) L) (kStar_pos hp.pos).le
  exact le_mul_of_one_le_left (Real.rpow_nonneg hp.pos.le _) (le_add_of_nonneg_right hy)

theorem high_cost (s : Scale P U L l w) :
    (P:ℝ)^(max 0 (l-alpha)-0.000023) ≤ margin P L := by
  have hp := s.toLarge
  have he : (P:ℝ)^(max 0 (l-alpha)) ≤ 1+(L:ℝ)/kStar P := by
    rcases le_total 0 (l-alpha) with h|h
    · rw [max_eq_right h,Real.rpow_sub hp.pos,s.size,kStar]
      exact le_add_of_nonneg_left zero_le_one
    rw [max_eq_left h,Real.rpow_zero]
    exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (kStar_pos hp.pos).le)
  refine (hp.raise (show _ ≤ max 0 (l-alpha)+ -c₀ by unfold c₀; linarith)).trans ?_
  rw [Real.rpow_add hp.pos]
  exact mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hp.pos.le _)

theorem sum_cost (s : Scale P U L l w) {m : ℕ} {W : ℕ → ℝ → ℝ}
    (hm : (m:ℝ) ≤ (P:ℝ)^(0.000005:ℝ))
    (hw : ∀ i < m, mass P L H (W i) ≤ (P:ℝ)^(max 0 (l-alpha)-0.000028)) :
    (∑ i ∈ range m, mass P L H (W i)) ≤ margin P L := by
  have hp := s.toLarge
  rw [← card_range m] at hm
  refine (hp.sum hm (fun i hi => hw i (mem_range.mp hi))).trans ?_
  exact (hp.raise (by linarith)).trans (high_cost s)

theorem total_cost (hp : Large P) (h₁ : a ≤ b+(P:ℝ)^(-0.14:ℝ))
    (h₂ : b ≤ c+d) (h₃ : c ≤ 1+C*(1+(L:ℝ)/kStar P)*residualScale P) (h₄ : d ≤ margin P L) :
    a ≤ 1+(C+2)*(1+(L:ℝ)/kStar P)*residualScale P := by
  have h₀ := (hp.raise (by norm_num [c₀] : (-0.14:ℝ) ≤ -c₀)).trans (base_margin hp L)
  unfold margin at h₄ h₀
  linarith

end KAM.III.Cells
