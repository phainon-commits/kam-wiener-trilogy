import KAM.III.PairLoudIterationBudget
import KAM.III.PairLoudQuadraticNormal

noncomputable section
namespace KAM.III.History.Loud
open Set Filter Finset
open scoped Topology

private theorem slice_iterated_diff {f : ℝ×ℝ → ℝ} {n j : ℕ}
    (hf : ContDiff ℝ n f) (hj : j ≤ n) (a x : ℝ) :
    ‖iteratedFDeriv ℝ j (fun y => f (a,y)-f (0,y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (a,x)-iteratedFDeriv ℝ j f (0,x)‖ := by
  let g : ℝ →L[ℝ] ℝ×ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  let h := fun z : ℝ×ℝ => f (z+(a,0))-f z
  have h' : ContDiff ℝ n h := (hf.comp (contDiff_id.add contDiff_const)).sub hf
  rw [show (fun y => f (a,y)-f (0,y))=h ∘ g by
    funext y
    simp [h,g]]
  rw [g.iteratedFDeriv_comp_right h' x (by exact_mod_cast hj)]
  have H := (iteratedFDeriv ℝ j h (g x)).norm_compContinuousLinearMap_le (fun _ => g)
  have hg : ‖g‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ
  have hp : (∏ _i : Fin j, ‖g‖) ≤ 1 := by
    simpa using (Finset.prod_le_prod (fun _ _ => norm_nonneg g) (fun _ _ => hg) :
      (∏ _i : Fin j, ‖g‖) ≤ ∏ _i : Fin j, (1:ℝ))
  refine H.trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans_eq ?_)
  change ‖iteratedFDeriv ℝ j ((f ∘ fun z : ℝ×ℝ => z+(a,0))-f) (g x)‖ = _
  have hTranslate : ContDiff ℝ n (f ∘ fun z : ℝ×ℝ => z+(a,0)) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [iteratedFDeriv_sub (hTranslate.of_le (by exact_mod_cast hj))
    (hf.of_le (by exact_mod_cast hj)),Pi.sub_apply]
  change ‖iteratedFDeriv ℝ j (fun z => f (z+(a,0))) (g x)-iteratedFDeriv ℝ j f (g x)‖ = _
  rw [iteratedFDeriv_comp_add_right]
  simp [g]

theorem small_compact_slices {f : ℝ×ℝ → ℝ} {n : ℕ} {a b e : ℝ}
    (hf : ContDiff ℝ n f) (hz : ∀ x, f (0,x)=0)
    (hsupp : ∀ t x, x ≤ a ∨ b ≤ x → f (t,x)=0) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → IteratedBudget n e (fun x => f (t,x)) := by
  let V (z : ℝ×ℝ) := ∑ j ∈ range (n+1), ‖iteratedFDeriv ℝ j f z-
    iteratedFDeriv ℝ j f (0,z.2)‖
  have hcont (j : ℕ) (hj : j ∈ range (n+1)) : Continuous (iteratedFDeriv ℝ j f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj))
  have hV : Continuous V := continuous_finsetSum _ fun j hj =>
    ((hcont j hj).sub ((hcont j hj).comp (continuous_const.prodMk continuous_snd))).norm
  let K : Set (ℝ×ℝ) := Icc (-1:ℝ) 1 ×ˢ Icc a b
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc : IsCompact K).uniformContinuousOn_of_continuous hV.continuousOn) e he
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,fun t ht => ⟨hf.comp (contDiff_const.prodMk contDiff_id),
    fun j hj x => ?_⟩⟩
  by_cases hx : x ∈ Icc a b
  · have ht₁ := abs_lt.mp (ht.trans_le (min_le_left _ _))
    have ht₂ := ht.trans_le (min_le_right _ _)
    have hp : (t,x) ∈ K := ⟨⟨by linarith only [ht₁.1],ht₁.2.le⟩,hx⟩
    have hp' : ((0:ℝ),x) ∈ K := ⟨by constructor <;> norm_num,hx⟩
    have hdist : dist (t,x) (0,x) < δ := by simpa [Prod.dist_eq,Real.dist_eq] using ht₂
    have H := hδ' (t,x) hp (0,x) hp' hdist
    have hV₀ : V (0,x)=0 := by simp [V]
    rw [Real.dist_eq,hV₀,sub_zero,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at H
    have hh := slice_iterated_diff hf hj t x
    rw [show (fun y => f (t,y)-f (0,y))=(fun y => f (t,y)) by simp [hz]] at hh
    exact hh.trans ((single_le_sum (f:=fun j => ‖iteratedFDeriv ℝ j f (t,x)-iteratedFDeriv ℝ j f (0,x)‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hj))).trans H.le)
  · have hh : x < a ∨ b < x := by
      by_cases h : a ≤ x
      · exact Or.inr (lt_of_not_ge (fun k => hx ⟨h,k⟩))
      · exact Or.inl (lt_of_not_ge h)
    have hloc : (fun y => f (t,y)) =ᶠ[𝓝 x] (fun _ => 0) := by
      rcases hh with hl | hr
      · filter_upwards [Iio_mem_nhds hl] with y hy
        exact hsupp t y (Or.inl hy.le)
      · filter_upwards [Ioi_mem_nhds hr] with y hy
        exact hsupp t y (Or.inr hy.le)
    have heq := (hloc.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds
    rw [heq]
    cases j with
    | zero => rw [norm_iteratedFDeriv_zero]; simpa using he.le
    | succ j => simpa only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero] using he.le

end KAM.III.History.Loud
