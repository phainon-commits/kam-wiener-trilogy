import KAM.III.RationalBandKernel
import KAM.III.RationalRankFiber

noncomputable section
namespace KAM.III
open Classical Finset Set Polynomial KAM.I.Strip

theorem rational_owned_pieces_charge {ι κ : Type*}
    (T : Finset ι) (S : Finset κ) (owner : κ → ι)
    (f : ι → ℂ) (piece : κ → ℂ) (err : ι → ℝ)
    (h : ∀ i ∈ T, ‖f i‖ ≤ err i+‖∑ q ∈ S.filter (fun q => owner q=i), piece q‖) :
    ∑ i ∈ T, ‖f i‖ ≤ (∑ i ∈ T, err i)+∑ q ∈ S, ‖piece q‖ := by
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  refine (sum_le_sum (fun i _ => norm_sum_le (S.filter (fun q => owner q=i)) piece)).trans ?_
  rw [sum_fiberwise_eq_sum_filter S T owner (fun q => ‖piece q‖)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => norm_nonneg _)

theorem rational_nested_band_kernel {U ν : ℕ} (I : Cells.Arc U)
    {a : ℝ → ℝ} (ha : ∀ x, |a x| ≤ 1)
    (u v Jd : Seq) (χ : ℝ → ℝ) (P L s z β : ℝ)
    {lo hi l r : ℤ} (hU : 0 < (U:ℝ)) (hl : l ≤ lo) (hr : hi ≤ r) :
    ‖∑ n ∈ (Finset.Icc lo hi).filter (fun n => n+(ν:ℤ) ∈ Finset.Icc l r),
      rationalSlopeMask u v U ν n s (P^(-β)) χ z *
        rationalNearKernel I a (Flow.liftJet u 0) v (0:Seq) Jd L ν n s z‖ ≤
      ‖rationalIntervalValue u v Jd χ P U ν z s L ((lo:ℝ)/U)
        ((min hi (r-(ν:ℤ)):ℤ)/U) β‖ := by
  rw [rational_integer_trim_to_physical hU hl hr]
  exact rational_band_kernel_bound I ha u v Jd χ P L s z β _ _

end KAM.III
