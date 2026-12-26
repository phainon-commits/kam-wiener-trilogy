import KAM.III.RationalBandRouting

noncomputable section
namespace KAM.III
open Classical Finset

theorem rational_paired_owned_sum {ι κ : Type*}
    (lags : Finset ℕ) (blocks : Finset ι) (labels : Finset (ℕ×ℚ)) (pieces : Finset κ)
    (owner : κ → ι) (label : κ → ℚ)
    (F : ℕ → κ → ℂ) (A : ℕ×ℚ → ℂ) (keep : ℕ → κ → Prop)
    (hA : ∀ q∈labels, ‖A q‖ ≤ 1) :
    (∑ ν ∈ lags, ∑ b ∈ blocks,
      ‖∑ q ∈ labels.filter (fun q => q.1=ν), ∑ k ∈ pieces.filter
        (fun k => owner k=b ∧ label k=q.2 ∧ keep ν k), A q*F ν k‖) ≤
      ∑ q ∈ labels, ∑ k ∈ pieces.filter (fun k => label k=q.2), ‖F q.1 k‖ := by
  let V ν := labels.filter (fun q => q.1=ν)
  let W (q : ℕ×ℚ) := pieces.filter (fun k => label k=q.2)
  let R (q : ℕ×ℚ) ν b := ∑ k ∈ pieces.filter (fun k => owner k=b ∧ label k=q.2 ∧ keep ν k), ‖F ν k‖
  have hN (ν : ℕ) (b : ι) :
      ‖∑ q ∈ V ν, ∑ k ∈ pieces.filter (fun k => owner k=b ∧ label k=q.2 ∧ keep ν k), A q*F ν k‖ ≤
      ∑ q ∈ V ν, R q ν b := by
    refine (norm_sum_le ..).trans (sum_le_sum (fun q hq => ?_))
    refine (norm_sum_le ..).trans (sum_le_sum (fun k _hk => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hA q (mem_filter.mp hq).1)
  refine (sum_le_sum (fun ν (_ : ν∈lags) => sum_le_sum (fun b _ => hN ν b))).trans ?_
  have hB (ν : ℕ) (q : ℕ×ℚ) : (∑ b ∈ blocks, R q ν b) ≤ ∑ k ∈ W q, ‖F ν k‖ := by
    have he (b : ι) :
        pieces.filter (fun k => owner k=b ∧ label k=q.2 ∧ keep ν k) ⊆
          (W q).filter (fun k => owner k=b) := by
      intro j hj
      obtain ⟨hm,howner,hlabel,_hk⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hlabel⟩,howner⟩
    refine (sum_le_sum (fun b (_hb : b∈blocks) =>
      sum_le_sum_of_subset_of_nonneg (he b) (fun k _ _ => norm_nonneg (F ν k)))).trans ?_
    rw [sum_fiberwise_eq_sum_filter (W q) blocks owner (fun k => ‖F ν k‖)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => norm_nonneg _)
  have hS : (∑ ν ∈ lags, ∑ b ∈ blocks, ∑ q ∈ V ν, R q ν b) ≤
    ∑ ν ∈ lags, ∑ q ∈ V ν, ∑ k ∈ W q, ‖F q.1 k‖ := by
    refine sum_le_sum (fun ν _ => ?_)
    rw [sum_comm]
    exact sum_le_sum fun q hq => by rw [(mem_filter.mp hq).2]; exact hB ν q
  refine hS.trans ?_
  change (∑ ν ∈ lags, ∑ q ∈ labels.filter (fun q => q.1=ν), ∑ k ∈ W q, ‖F q.1 k‖) ≤ _
  rw [sum_fiberwise_eq_sum_filter labels lags Prod.fst (fun q => ∑ k ∈ W q, ‖F q.1 k‖)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sum_nonneg (fun _ _ => norm_nonneg _))

end KAM.III
