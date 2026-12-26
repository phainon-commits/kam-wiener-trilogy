import KAM.III.PairLoudIterated

noncomputable section
namespace KAM.III.History.Loud
open Set Finset

theorem iterated_slice_bound {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {n i : ℕ} (hf : ContDiff ℝ n f) (hi : i ≤ n) (a : E) (x : F) :
    ‖iteratedFDeriv ℝ i (fun x => f (a,x)) x‖ ≤ ‖iteratedFDeriv ℝ i f (a,x)‖ := by
  let g : F →L[ℝ] E×F := ContinuousLinearMap.inr ℝ E F
  let h := fun z : E×F => f (z+(a,0))
  have hc : ContDiff ℝ n h := hf.comp (contDiff_id.add contDiff_const)
  rw [show (fun x => f (a,x)) = h ∘ g by
    funext y
    simp [Function.comp_apply,h,g]]
  rw [g.iteratedFDeriv_comp_right hc x (by exact_mod_cast hi)]
  have H := (iteratedFDeriv ℝ i h (g x)).norm_compContinuousLinearMap_le (fun _ => g)
  refine H.trans ?_
  have hg : ‖g‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ E F
  have hprod : (∏ _j : Fin i, ‖g‖) ≤ 1 := by
    simpa using (Finset.prod_le_prod (fun _ _ => norm_nonneg g) (fun _ _ => hg) :
      (∏ _j : Fin i, ‖g‖) ≤ ∏ _j : Fin i, (1:ℝ))
  refine (mul_le_of_le_one_right (norm_nonneg _) hprod).trans_eq ?_
  unfold h
  rw [iteratedFDeriv_comp_add_right]
  simp [g]

/-- A compact family of smooth periodic profiles has one derivative bound
through every fixed order, uniformly over the independent angles. -/
theorem uniform_periodic_jets {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {d n : ℕ}
    {f : E × (Fin d → ℝ) → G} {S : Set E}
    (hS : IsCompact S) (hf : ContDiff ℝ n f)
    (hper : ∀ a ∈ S, ∀ x : Fin d → ℝ, ∀ k : Fin d → ℤ,
      f (a,x+(fun i => (k i:ℝ)))=f (a,x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ S, BoundedJets n B (fun x => f (a,x)) := by
  let K : Set (Fin d → ℝ) := { x | ∀ i, x i ∈ Icc (0:ℝ) 1 }
  have hK : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  let V (z : E × (Fin d → ℝ)) := ∑ i ∈ range (n+1), ‖iteratedFDeriv ℝ i f z‖
  have hV : Continuous V := by
    unfold V
    exact continuous_finsetSum _ (fun i hi =>
      (hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))).norm)
  obtain ⟨B,hB⟩ := (hS.prod hK).exists_bound_of_continuousOn hV.continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun a ha => ?_⟩
  have hslice : ContDiff ℝ n (fun x => f (a,x)) := by fun_prop
  apply BoundedJets.of_iterated hslice
  intro i hi x
  let y : Fin d → ℝ := fun j => Int.fract (x j)
  let k : Fin d → ℤ := fun j => ⌊x j⌋
  have hy : y ∈ K := fun j => ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hx : x=y+(fun j => (k j:ℝ)) := by
    funext j
    change x j = x j - (⌊x j⌋:ℤ) + (⌊x j⌋:ℤ)
    exact (sub_add_cancel _ _).symm
  have hper' := iterated_periodic_add (f:=fun u => f (a,u))
    (v:=fun j => (k j:ℝ)) (fun w => hper a ha w k) i y
  calc
    _ = ‖iteratedFDeriv ℝ i (fun x => f (a,x)) y‖ := by rw [← hper',← hx]
    _ ≤ ‖iteratedFDeriv ℝ i f (a,y)‖ := iterated_slice_bound hf hi a y
    _ ≤ V (a,y) := by
      unfold V
      exact single_le_sum (f:=fun j => ‖iteratedFDeriv ℝ j f (a,y)‖)
        (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi))
    _ = ‖V (a,y)‖ := (Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).symm
    _ ≤ B := hB _ ⟨ha,hy⟩
    _ ≤ max 0 B := le_max_right _ _

end KAM.III.History.Loud
