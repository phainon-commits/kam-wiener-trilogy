import KAM.III.RationalPairedLags

noncomputable section
namespace KAM.III
open Finset
theorem signed_paired_group_average {ι : Type*} {S : Finset ι} {νs : Finset (ℕ×ℚ)} {D : ℕ}
    (intervalLabel : ι → ℚ) (a b : ι → ℝ)
    (value : ℕ → ι → ℂ) (cost : ℕ×ℚ → ℝ)
    {P v w γ C : ℝ} (hP : 1 ≤ P) (hD : 0 < D) (hC : 1 ≤ C)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, a i ≤ b i) (hr : ∀ i ∈ S, b i ≤ 1)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hN : (S.card:ℝ) ≤ (C-1)*P^v)
    (hν : ∀ ν ∈ νs, 1 ≤ ν.1 ∧ ν.1 ≤ D ∧ ν.2.den ∣ ν.1)
    (hDen : ∀ ν ∈ νs, P^γ/C ≤ (ν.2.den:ℝ))
    (hIntervals : ∀ ν ∈ νs, ν.2 ∈ S.image intervalLabel)
    (hCost : ∀ ν ∈ νs,
      cost ν ≤ ∑ i ∈ S.filter (fun i => intervalLabel i=ν.2), ‖value ν.1 i‖)
    (hOne : ∀ ν ∈ νs, ∀ i ∈ S, intervalLabel i=ν.2 →
      ‖value ν.1 i‖ ≤ C*P^(-(w-γ+0.0002))*(b i-a i+P^(-v))) :
    (∑ ν ∈ νs, cost ν)/(D:ℝ) ≤ C^3*P^(-w-0.0002) := by
  let A := rationalAllowance S intervalLabel a b P v
  have hA := rational_allowance_nonneg hP hb (label := intervalLabel) (v := v)
  have hS := rational_allowances_sum S intervalLabel a b hP (sub_nonneg.mpr hC) ha hb hr hs hN
  have hSub : νs.image Prod.snd ⊆ S.image intervalLabel := by
    intro q hq
    obtain ⟨ν,hν',rfl⟩ := mem_image.mp hq
    exact hIntervals ν hν'
  have hSum : (∑ q ∈ νs.image Prod.snd, A q) ≤ C := by
    have hM := sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ => hA q)
    change (∑ q ∈ νs.image Prod.snd, A q) ≤ ∑ q ∈ S.image intervalLabel, A q at hM
    exact hM.trans (hS.trans_eq (by ring))
  refine rational_pairs_allowance_average hP hD (zero_lt_one.trans_le hC) hν hDen A cost (fun q _ => hA q) hSum ?_
  intro ν hv
  refine (hCost ν hv).trans ?_
  unfold A rationalAllowance
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  exact hOne ν hv i (mem_filter.mp hi).1 (mem_filter.mp hi).2

end KAM.III
