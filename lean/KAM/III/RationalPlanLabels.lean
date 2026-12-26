import KAM.III.RationalPlanGeometry
import KAM.III.RationalDyadicCount

noncomputable section
namespace KAM.III
open Finset

def rationalDyadicIndex (x : ℝ) : ℤ := ⌊Real.log x/Real.log 2⌋

def rationalLabelSize (P U W : ℝ) (q : ℚ) : ℝ := U*W/P*|(q:ℝ)-P/U|

def rationalLabelGroup (P U W : ℝ) (q : ℚ) : ℤ×ℤ :=
  (rationalDyadicIndex q.den,rationalDyadicIndex (rationalLabelSize P U W q))

def rationalPlanPairs (P U D : ℕ) (C w : ℝ) : Finset (ℕ×ℤ) :=
  (Finset.Ico 1 D).biUnion fun ν => (Cells.nearby P U ν C w).image (Prod.mk ν)

def rationalPlanLabels (P U D : ℕ) (W C w : ℝ) : Finset ℚ :=
  ((rationalPlanPairs P U D C w).image (fun q => rationalLabel q.1 q.2)).filter
    (fun q => (q.den:ℝ) ≤ (P:ℝ)^(w+0.00012) ∧ 0 < rationalLabelSize P U W q)

def rationalPlanGroups (P U D : ℕ) (W C w : ℝ) : Finset (ℤ×ℤ) :=
  (rationalPlanLabels P U D W C w).image (rationalLabelGroup P U W)

theorem rational_plan_label_mem {P U D ν : ℕ} {W C w : ℝ} {j : ℤ}
    (hν : ν∈Finset.Ico 1 D) (hj : j∈Cells.nearby P U ν C w)
    (hDen : ((rationalLabel ν j).den:ℝ) ≤ (P:ℝ)^(w+0.00012))
    (hSize : 0 < rationalLabelSize P U W (rationalLabel ν j)) :
    rationalLabel ν j ∈ rationalPlanLabels P U D W C w := by
  apply mem_filter.mpr
  have hp : (ν,j) ∈ rationalPlanPairs P U D C w := by
    unfold rationalPlanPairs
    exact mem_biUnion.mpr ⟨ν,hν,mem_image_of_mem (Prod.mk ν) hj⟩
  exact ⟨mem_image_of_mem (fun q : ℕ×ℤ => rationalLabel q.1 q.2) hp,hDen,hSize⟩

theorem rational_plan_group_count {P U D : ℕ} {W C w : ℝ} {A B : ℝ}
    (hP : 1 ≤ (P:ℝ)) (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : 0 ≤ w+0.00012)
    (hSize : ∀ q ∈ rationalPlanLabels P U D W C w,
      rationalLabelSize P U W q ∈ Set.Icc ((P:ℝ)^(-A)) ((P:ℝ)^B)) :
    ((rationalPlanGroups P U D W C w).card:ℝ) ≤
      ((w+0.00012)/Real.log 2+2)*((A+B)/Real.log 2+2)*(1+Real.log P)^2 := by
  apply rational_dyadic_pair_count hP (by positivity)
  · refine (rational_dyadic_count hP (A:=0) le_rfl hw _ ?_).trans_eq (by rw [zero_add])
    intro k hk
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hk
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hg
    refine ⟨q.den,⟨?_,(mem_filter.mp hq).2.1⟩,rfl⟩
    rw [neg_zero,Real.rpow_zero]
    exact Nat.one_le_cast.mpr q.den_pos
  · apply rational_dyadic_count hP hA hB
    intro k hk
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hk
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hg
    exact ⟨_,hSize q hq,rfl⟩

end KAM.III
