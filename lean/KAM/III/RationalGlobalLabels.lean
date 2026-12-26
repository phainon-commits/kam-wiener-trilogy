import KAM.III.RationalLabelUpper
import KAM.III.RationalPairLaw

noncomputable section
namespace KAM.III
open Classical Finset Set

theorem rational_planned_label_sizes {P U D : ℕ} {T w R : ℝ}
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ))
    (hU₀ : (P:ℝ)^(0.5:ℝ) ≤ 2*U) (hU₁ : (U:ℝ) ≤ (P:ℝ)^(0.5:ℝ))
    (hT : T=(P:ℝ)^(0.5-rationalA+w)) (hR : 0 ≤ R) (hw : w ≤ 0.00958)
    (hLate₀ : 16 ≤ (P:ℝ)^(0.0006:ℝ)) (hLate₁ : 2*R ≤ (P:ℝ)^(0.0016:ℝ))
    (law : RationalLabelLaw P U) :
    ∀ q∈rationalPlanLabels P U D T R w, rationalLabelSize P U T q ∈
      Icc ((P:ℝ)^(-(0.025:ℝ))) ((P:ℝ)^(0.050:ℝ)) := by
  intro q hq
  obtain ⟨hQ,hDen,_hSize⟩ := mem_filter.mp hq
  have hDist := law q (hDen.trans (pow_order hP (by linarith)))
  have hLo := rational_small_label_size_lower hP hU hU₀ hU₁ hT
    rationalA_range.2 hw hLate₀ hDen hDist
  refine ⟨hLo,?_⟩
  obtain ⟨⟨ν,j⟩,hPair,rfl⟩ := mem_image.mp hQ
  obtain ⟨m,hm,hV⟩ := mem_biUnion.mp hPair
  obtain ⟨k,hk,hk'⟩ := mem_image.mp hV
  have h₁ : m=ν := congrArg Prod.fst hk'
  have h₂ : k=j := congrArg Prod.snd hk'
  subst m
  subst k
  have hν : 0 < ν := (Finset.mem_Ico.mp hm).1
  have hs : |Cells.shift P U ν j| ≤ R/P+R*((ν:ℝ)/U)*(P:ℝ)^(0.0484:ℝ)/T := by
    unfold Cells.nearby at hk
    rw [if_neg hν.ne'] at hk
    simpa only [Cells.closeRadius,Cells.node_eq,Int.cast_natCast,← hT] using (mem_filter.mp hk).2
  have H := rational_near_label_size_upper hP hU hU₀ hU₁ hν hT
    (hw.trans (by linarith only [rationalA_range.1])) hR hs
  refine H.trans ((mul_le_mul_of_nonneg_right hLate₁ (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add (zero_lt_one.trans_le hP)]
  norm_num

theorem rational_planned_group_bound {P U D : ℕ} {T w R : ℝ}
    (hP : 1 ≤ (P:ℝ)) (hw : 0 ≤ w) (hw' : w ≤ 0.00958)
    (hSize : ∀ q∈rationalPlanLabels P U D T R w, rationalLabelSize P U T q ∈
      Icc ((P:ℝ)^(-(0.025:ℝ))) ((P:ℝ)^(0.050:ℝ))) :
    ((rationalPlanGroups P U D T R w).card:ℝ) ≤
      ((0.0097:ℝ)/Real.log 2+2)*((0.075:ℝ)/Real.log 2+2)*(1+Real.log P)^2 := by
  have H := rational_plan_group_count hP (by norm_num : (0:ℝ)≤0.025) (by norm_num : (0:ℝ)≤0.050)
    (by linarith : 0≤w+0.00012) hSize
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show (0.025:ℝ)+0.050=0.075 by norm_num] at H
  have hL : (w+0.00012)/Real.log 2+2 ≤ (0.0097:ℝ)/Real.log 2+2 := by
    exact add_le_add (div_le_div_of_nonneg_right (by linarith only [hw']) h₂.le) le_rfl
  exact H.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hL (by positivity)) (sq_nonneg _))

end KAM.III
