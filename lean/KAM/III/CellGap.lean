import KAM.III.CellNodes
import KAM.III.CellFarCount

/-! Outside the retained grid the drift and both correction slopes fit in the phase gap. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {ν : ℕ} {I : Arc U} {R : ℝ}


theorem level_pay (s : Scale P U L l w) :
    8*(P:ℝ)^(1.99:ℝ) ≤ (L:ℝ)*level P w := by
  have hp := s.toLarge
  have h₈ := hp.small.lower (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  rw [s.size,level,← Real.rpow_add hp.pos]
  exact ((h₈.mul (hp.power _)).relax (by
    unfold fee
    linarith [s.coarse.1,s.start,rationalA_range.2])).le

theorem far_gap (hp : Large P) (hw : 0 ≤ w) (hR : 1 ≤ R) (hc : 32*C ≤ R)
    (hj : j ∈ indices P) (hn : j ∉ nearby P U ν R w) :
    2*C*(P:ℝ)^(0.0484:ℝ)* |node U ν| + 2*(P:ℝ)^(-0.79:ℝ) ≤
      level P w/8* |shift P U ν j| := by
  have ht := far_lower hp hR hj hn
  have hl := mul_le_mul (level_floor hp hw) ht (Real.rpow_nonneg hp.pos.le _) (level_pos hp _).le
  rw [← Real.rpow_add hp.pos] at hl
  have h₀ : 32*(P:ℝ)^(-0.79:ℝ) ≤ level P w* |shift P U ν j| :=
    ((hp.small.lower (by norm_num) (by norm_num : (32:ℝ) ≤ 1000000)).mul
      (hp.power _)).relax (by norm_num [fee]) |>.le.trans hl
  have hr := zero_le_one.trans hR
  have he : 32*C*(P:ℝ)^(0.0484:ℝ)* |node U ν| ≤ level P w* |shift P U ν j| := by
    by_cases hv : ν = 0
    · subst ν
      simpa [node] using mul_nonneg (level_pos hp w).le (abs_nonneg (shift P U 0 j))
    rw [nearby,if_neg hv] at hn
    have h₁ : closeRadius P U ν R w ≤ |shift P U ν j| :=
      le_of_not_ge fun hv' => hn (mem_filter.mpr ⟨hj,hv'⟩)
    have hu : 0 ≤ node U ν := by rw [node,Int.cast_natCast]; exact mul_nonneg (by positivity) (step_nn _)
    have h₂ : R*node U ν*(P:ℝ)^(0.0484:ℝ)/level P w ≤ |shift P U ν j| :=
      (le_add_of_nonneg_left (div_nonneg hr hp.pos.le)).trans h₁
    rw [abs_of_nonneg hu,mul_comm (level P w)]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hp.pos.le _)) hu).trans ?_
    rw [mul_right_comm]
    exact (div_le_iff₀ (level_pos hp _)).mp h₂
  linarith only [he,h₀]

end KAM.III.Cells
