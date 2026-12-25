import KAM.I.Lift
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Uniqueness at an irrational rotation. -/
namespace KAM.I

/-- The competitor need not be monotone or differentiable. -/
theorem LiftSolution.unique {ω : ℝ} {F h H : ℝ → ℝ} (hω : Irrational ω)
    (hh : LiftSolution ω F h) (hmono : StrictMono h) (hH : LiftSolution ω F H) : H = h :=
  LiftSolution.unique_dense (dense_addSubgroupClosure_pair_iff.mpr (by simpa using hω))
    hh hmono hH

end KAM.I
