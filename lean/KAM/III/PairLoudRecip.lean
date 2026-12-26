import KAM.III.PairLoudIterationBudget
import KAM.III.PairLoudShapes

noncomputable section
namespace KAM.III.History.Loud
open Set

/-- A smooth reciprocal agreeing with the actual inverse on the range of
all denominators used in the inverse equation. -/
def boundedRecip (x : ℝ) : ℝ :=
  (1+x*LoudPhase.interior (-0.75) (-0.5) 0.5 0.75 x)⁻¹

private theorem recip_denom_pos (x : ℝ) :
    0 < 1+x*LoudPhase.interior (-0.75) (-0.5) 0.5 0.75 x := by
  by_cases hx : x ∈ Ioo (-0.75:ℝ) 0.75
  ·
    have hb := LoudPhase.interior_bounds (-0.75) (-0.5) 0.5 0.75 x
    have hlo : -(0.75:ℝ) < x := hx.1
    by_cases h : 0 ≤ x
    · linarith only [mul_nonneg h hb.1]
    · have H := mul_le_mul_of_nonpos_left hb.2 (le_of_not_ge h)
      linarith only [H,hlo]
  · have hx' : x ≤ -0.75 ∨ 0.75 ≤ x := by simpa only [Set.mem_Ioo,not_and_or,not_lt] using hx
    rw [LoudPhase.interior_zero (by norm_num) (by norm_num) hx',mul_zero,add_zero]
    norm_num

theorem boundedRecip_eq {x : ℝ} (hx : |x| ≤ 1/2) : boundedRecip x = (1+x)⁻¹ := by
  have hx' : x ∈ Icc (-0.5:ℝ) 0.5 := by
    convert abs_le.mp hx using 1; norm_num
  simp only [boundedRecip,LoudPhase.interior_one (by norm_num : (-0.75:ℝ) < -0.5)
    (by norm_num : (0.5:ℝ)<0.75) hx',mul_one]

theorem boundedRecip_contDiff (n : ℕ) : ContDiff ℝ n boundedRecip := by
  unfold boundedRecip
  exact (contDiff_const.add (contDiff_id.mul (LoudPhase.interior_contDiff ..))).inv
    (fun x => (recip_denom_pos x).ne')

theorem boundedRecip_local_budget (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ n, ∀ x : ℝ, |x| ≤ 1/2 → ‖iteratedFDeriv ℝ j boundedRecip x‖ ≤ B := by
  let V : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ j boundedRecip x‖
  have hV : Continuous V := by
    unfold V
    apply continuous_finsetSum
    intro j hj
    exact ((boundedRecip_contDiff n).continuous_iteratedFDeriv
      (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj))).norm
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(-0.5:ℝ)) (b:=0.5)).exists_bound_of_continuousOn hV.continuousOn
  refine ⟨max 1 B,le_max_left _ _,fun j hj x hx => ?_⟩
  have hx' : x ∈ Icc (-0.5:ℝ) 0.5 := by convert abs_le.mp hx using 1; norm_num
  have hv : 0 ≤ V x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc
    _ ≤ V x := Finset.single_le_sum (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    _ = ‖V x‖ := (Real.norm_of_nonneg hv).symm
    _ ≤ B := hB x hx'
    _ ≤ _ := le_max_right _ _

end KAM.III.History.Loud
