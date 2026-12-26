import KAM.III.RationalBandTrim

noncomputable section
namespace KAM.III
open Classical Set Finset Polynomial

set_option maxHeartbeats 800000 in
theorem rational_rank_same_mask {P U : ℕ} {p : ℝ[X]} {n m : ℤ}
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ))
    (hn : n∈Cells.cells U) (hm : m∈Cells.cells U)
    (h₁ : (n:ℝ)/U ∉ rationalPlanCuts P U p) (h₂ : (m:ℝ)/U ∉ rationalPlanCuts P U p)
    (hRank : cutRank (rationalPlanCuts P U p) ((n:ℝ)/U)=
      cutRank (rationalPlanCuts P U p) ((m:ℝ)/U)) :
    rationalBlockOwner P n=rationalBlockOwner P m ∧ slowClass P p U n=slowClass P p U m := by
  let x := (n:ℝ)/U
  let y := (m:ℝ)/U
  have hAvoid : ∀ t ∈ Icc (min x y) (max x y), t ∉ rationalPlanCuts P U p := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact cutRank_interval h hRank h₂
    · rw [min_eq_right h,max_eq_left h]
      exact cutRank_interval h hRank.symm h₁
  have Hn := rational_owner_spec hP hn
  have Hm := rational_owner_spec hP hm
  refine ⟨rational_plan_block_const hU Hn.2 Hm.2 Hn.1 Hm.1
    (fun t ht ht' => hAvoid t ht (mem_union_right _ ht')),?_⟩
  exact slowClassOf_constant (p:=(P:ℝ)) (b:=p) (x:=x) (y:=y) (fun t ht ht' => hAvoid t ht (mem_union_left _ ht'))
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩

theorem rational_rank_mask_mem {P U : ℕ} {p : ℝ[X]} {n m : ℤ}
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ))
    (hn : n∈Cells.cells U) (hm : m∈Cells.cells U)
    (h₁ : (n:ℝ)/U ∉ rationalPlanCuts P U p) (h₂ : (m:ℝ)/U ∉ rationalPlanCuts P U p)
    (hRank : cutRank (rationalPlanCuts P U p) ((n:ℝ)/U)=
      cutRank (rationalPlanCuts P U p) ((m:ℝ)/U)) :
    n∈Cells.mask P U (rationalBlockOwner P m) (slowClass P p U) (slowClass P p U m) := by
  have H := rational_rank_same_mask hP hU hn hm h₁ h₂ hRank
  apply mem_filter.mpr
  exact ⟨H.1 ▸ (rational_owner_spec hP hn).2,H.2⟩

end KAM.III
