import KAM.III.CellCover
import KAM.III.CellCompare

/-! Sizes of displacements within a block and within the lag window. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}


theorem node_sub (i j : ℤ) (U : ℕ) : node U (i-j) = node U i-node U j := by
  simp [node,sub_mul]

theorem step_nn (U : ℕ) : 0 ≤ step U := inv_nonneg.mpr (by positivity)
theorem block_distance (s : Scale P U L l w) {b : ℕ}
    (hi : i ∈ portion P U b) (hj : j ∈ portion P U b) :
    |node U (i-j)| ≤ (P:ℝ)^(-0.06999:ℝ) := by
  have h₁ := mem_Ico.mp hi
  have h₂ := mem_Ico.mp hj
  have hw := stop_bound P U b
  have hh : |i-j| ≤ (width P:ℤ) := abs_le.mpr (by omega)
  have hd : |((i-j:ℤ):ℝ)| ≤ width P := by exact_mod_cast hh
  rw [node,abs_mul,abs_of_nonneg (step_nn U)]
  have hp := s.toLarge
  exact (mul_le_mul (hd.trans (width_bound hp).1) s.length (step_nn _) (Real.rpow_nonneg hp.pos.le _)).trans
    (((hp.power _).mul (hp.power _)).relax (by norm_num)).le

theorem lag_distance (s : Scale P U L l w) {ν : ℕ} (hd : (D:ℝ) ≤ (P:ℝ)^(0.156:ℝ))
    (hν : ν ∈ range D) : |node U ν| ≤ (P:ℝ)^(-0.3439:ℝ) := by
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hν).le
  have hp := s.toLarge
  rw [node,Int.cast_natCast,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (step_nn U))]
  exact (mul_le_mul (ht.trans hd) s.length (step_nn _) (Real.rpow_nonneg hp.pos.le _)).trans
    (((hp.power _).mul (hp.power _)).relax (by norm_num)).le

theorem arc_distance (s : Scale P U L l w) {I : Arc U}
    (hlen : I.right-I.left ≤ (P:ℝ)^(-0.00193:ℝ)*step U)
    (hx : x ∈ Set.Icc I.left I.right) (hy : y ∈ Set.Icc I.left I.right) :
    |y-x| ≤ (P:ℝ)^(-0.501929:ℝ) := by
  have h₁ : |y-x| ≤ I.right-I.left :=
    abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2])
  have hp := s.toLarge
  exact (h₁.trans hlen).trans
    (((hp.power _).mul ((hp.power _).lower (step_nn _) s.length)).relax (by norm_num)).le

end KAM.III.Cells
