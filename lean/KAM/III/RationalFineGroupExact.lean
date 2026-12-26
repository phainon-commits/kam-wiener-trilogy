import KAM.III.RationalFineGrouping

noncomputable section
namespace KAM.III
open Classical KAM.I.Strip Set Finset MeasureTheory

theorem rational_fine_error_groups_exact {P U ν D : ℕ} (S : Cells.Chunk U) (a : ℝ → ℝ) (u v Jd : Seq)
    (L R w T ell : ℝ) (i : Fin 8) (z : ℝ) (hν : ν∈Finset.Ico 1 D) :
    rationalMaskedChunk S a u v 0 Jd L P ν R w rationalCutoff (fun _ => (P:ℝ)^(-(0.27:ℝ))) z-
      rationalFinalKernel S a u v Jd P ν L R w T ell i z =
      ∑ g ∈ rationalPlanGroups P U D T R w, rationalFineErrorGroup (P:=P) (ν:=ν) S a u v Jd L R w T ell i g z := by
  let J := Cells.nearby P U ν R w
  let N := Cells.pairs S.members ν
  let b j := rationalLabelGroup P U T (rationalLabel ν j)
  let K j := rationalFinalChoice P U T ell w i ν j
  let G j := ∑ n ∈ N, rationalFineDifference S.arc a u v Jd L ν n (Cells.shift P U ν j)
    ((P:ℝ)^(-(0.27:ℝ))) ((P:ℝ)^(-(rationalPlanLedger P w ell (b j) ν).betaExp)) z
  have hMap (j : ℤ) (hj : j∈J.filter K) : b j∈rationalPlanGroups P U D T R w := by
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hj
    exact mem_image_of_mem _ (rational_plan_label_mem hν h₀ h₁.2.1 h₁.2.2.1)
  have hEq :
      (∑ g ∈ rationalPlanGroups P U D T R w, rationalFineErrorGroup (P:=P) (ν:=ν) S a u v Jd L R w T ell i g z)
        = ∑ j ∈ J.filter K, G j := by
    rw [← sum_fiberwise_of_maps_to hMap G]
    apply sum_congr rfl
    intro g _
    unfold rationalFineErrorGroup rationalGroupShifts
    apply sum_congr rfl
    intro j hj
    have H : b j=g := (mem_filter.mp hj).2
    simp only [G,H,N]
  rw [hEq,sum_filter]
  unfold rationalFinalKernel rationalMaskedChunk
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_sub_distrib]
  by_cases h : K j
  · rw [if_pos h]
    have hη := rational_final_eta_of_regular h
    exact sum_congr rfl (fun n _ => by simp only [rationalFineDifference,hη,sub_mul,b])
  · rw [if_neg h]
    have hη : rationalFinalEta P U T ell w i ν j=(P:ℝ)^(-(0.27:ℝ)) := if_neg h
    simp only [hη,sub_self,sum_const_zero]

end KAM.III
