import KAM.III.RationalAllowances
import KAM.III.LedgerRationalGoal

noncomputable section
namespace KAM.III
open Finset

theorem signed_label_group_average {ι : Type*} {S : Finset ι} {νs : Finset ℕ} {D : ℕ}
    (intervalLabel : ι → ℚ) (lagLabel : ℕ → ℚ) (a b : ι → ℝ)
    (value : ℕ → ι → ℂ) (cost : ℕ → ℝ)
    {P v w γ C : ℝ} (hP : 1 ≤ P) (hD : 0 < D) (hC : 1 ≤ C)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, a i ≤ b i) (hr : ∀ i ∈ S, b i ≤ 1)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hN : (S.card:ℝ) ≤ (C-1)*P^v)
    (hν : ∀ ν ∈ νs, 1 ≤ ν ∧ ν ≤ D ∧ (lagLabel ν).den ∣ ν)
    (hDen : ∀ ν ∈ νs, P^γ/C ≤ ((lagLabel ν).den:ℝ))
    (hIntervals : ∀ ν ∈ νs, lagLabel ν ∈ S.image intervalLabel)
    (hCost : ∀ ν ∈ νs,
      cost ν ≤ ‖∑ i ∈ S.filter (fun i => intervalLabel i=lagLabel ν), value ν i‖)
    (hOne : ∀ ν ∈ νs, ∀ i ∈ S, intervalLabel i=lagLabel ν →
      ‖value ν i‖ ≤ C*P^(-(w-γ+0.0002))*(b i-a i+P^(-v))) :
    (∑ ν ∈ νs, cost ν)/(D:ℝ) ≤ C^3*P^(-w-0.0002) := by
  let A := rationalAllowance S intervalLabel a b P v
  have hA := rational_allowance_nonneg hP hb (label := intervalLabel) (v := v)
  have hS := rational_allowances_sum S intervalLabel a b hP (sub_nonneg.mpr hC) ha hb hr hs hN
  have hSub : νs.image lagLabel ⊆ S.image intervalLabel := by
    intro q hq
    obtain ⟨ν,hν',rfl⟩ := mem_image.mp hq
    exact hIntervals ν hν'
  have hSum : (∑ q ∈ νs.image lagLabel, A q) ≤ C := by
    have hM := sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ => hA q)
    change (∑ q ∈ νs.image lagLabel, A q) ≤ ∑ q ∈ S.image intervalLabel, A q at hM
    exact hM.trans (hS.trans_eq (by ring))
  refine rational_allowance_average lagLabel hP hD (zero_le_one.trans hC) hν hDen
    (zero_lt_one.trans_le hC) A cost (fun q _ => hA q) hSum ?_
  intro ν hv
  refine (hCost ν hv).trans ((norm_sum_le _ _).trans ?_)
  unfold A rationalAllowance
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact hOne ν hv i (mem_filter.mp hi).1 (mem_filter.mp hi).2

end KAM.III
