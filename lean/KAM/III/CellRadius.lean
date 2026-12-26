import KAM.III.CellBoundary

/-! A single small radius for every slow force used in the signed estimate. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

open Wiener (X proj)
open Filter
variable {hw : Irrational ω} {d : SparsePairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}


structure Admissible (C t : ℝ) : Prop where
  pos : 0 < t
  fast : t ≤ fastRadius C
  rotate : 4*rotationGlobalConstant C*t ≤ 1
  inverse : logTailConstant slowInverseConstant*t ≤ 1/32

theorem choose_radius (reg : Shell.Regime ω 2 1 C r) : ∃ t, Admissible C t := by
  let a := 4*rotationGlobalConstant C
  let b := logTailConstant slowInverseConstant
  let t := min (fastRadius C) (min (1/(|a| + 1)) ((1/32)/(|b| + 1)))
  have hf := fastRadius_pos reg
  have ht : 0 < t := by unfold t; positivity
  have he : t ≤ 1/(|a| + 1) := (min_le_right ..).trans (min_le_left ..)
  have hd : t ≤ (1/32)/(|b| + 1) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨t,ht,min_le_left ..,?_,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self a).trans (le_add_of_nonneg_right zero_le_one)) ht.le).trans
      ((le_div_iff₀ (by positivity)).mp he)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self b).trans (le_add_of_nonneg_right zero_le_one)) ht.le).trans
    ((le_div_iff₀ (by positivity)).mp hd)

theorem Admissible.source (ht : Admissible C t) (s : Stage d C t j K N)
    (ha : ‖a‖ ≤ t) : SlowSource ω (d.P (j+1)) C (slowLift ω K a) := by
  have hr := rotationGlobalConstant_pos s.reg.positive
  refine ⟨a,?_,s.force_small ha,ha.trans s.one,?_,?_⟩
  · rw [s.split]
    rfl
  · exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans ht.rotate
  exact (mul_le_mul_of_nonneg_left ha (by unfold logTailConstant; positivity)).trans ht.inverse

end KAM.III.Cells
