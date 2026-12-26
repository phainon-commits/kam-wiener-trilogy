import KAM.III.RationalFinalKernel

noncomputable section
namespace KAM.III
open Classical Finset KAM.I.Strip

def rationalFinalShiftTerms {U : ℕ} (S : Cells.Chunk U) (a : ℝ → ℝ) (u v Jd : Seq)
    (P ν : ℕ) (L w T ell : ℝ) (i : Fin 8) (z : ℝ) (j : ℤ) : ℂ :=
  let s := Cells.shift P U ν j
  ∑ n ∈ Cells.pairs S.members ν,
    rationalSlopeMask u v U ν n s (rationalFinalEta P U T ell w i ν j) rationalCutoff z *
      rationalNearKernel S.arc a (Flow.liftJet u 0) v 0 Jd L ν n s z

def rationalFinalGroup {U : ℕ} (S : Cells.Chunk U) (a : ℝ → ℝ) (u v Jd : Seq)
    (P ν : ℕ) (L C w T ell : ℝ) (i : Fin 8) (z : ℝ) (g : ℤ×ℤ) : ℂ :=
  ∑ j ∈ ((Cells.nearby P U ν C w).filter (rationalFinalChoice P U T ell w i ν)).filter
    (fun j => rationalLabelGroup P U T (rationalLabel ν j)=g),
    rationalFinalShiftTerms S a u v Jd P ν L w T ell i z j

def rationalFinalRemainder {U : ℕ} (S : Cells.Chunk U) (a : ℝ → ℝ) (u v Jd : Seq)
    (P ν : ℕ) (L C w T ell : ℝ) (i : Fin 8) (z : ℝ) : ℂ :=
  ∑ j ∈ (Cells.nearby P U ν C w).filter (fun j => ¬rationalFinalChoice P U T ell w i ν j),
    rationalFinalShiftTerms S a u v Jd P ν L w T ell i z j

theorem rational_final_group_sum {U P ν D : ℕ} (S : Cells.Chunk U) (a : ℝ → ℝ)
    (u v Jd : Seq) (L C w T ell : ℝ) (i : Fin 8) (z : ℝ)
    (hν : ν ∈ Finset.Ico 1 D) :
    rationalFinalKernel S a u v Jd P ν L C w T ell i z =
      (∑ g ∈ rationalPlanGroups P U D T C w, rationalFinalGroup S a u v Jd P ν L C w T ell i z g)
        +rationalFinalRemainder S a u v Jd P ν L C w T ell i z := by
  let V := Cells.nearby P U ν C w
  let g j := rationalLabelGroup P U T (rationalLabel ν j)
  let F := rationalFinalShiftTerms S a u v Jd P ν L w T ell i z
  let K := rationalFinalChoice P U T ell w i ν
  have hMap (j : ℤ) (hj : j∈V.filter K) : g j∈rationalPlanGroups P U D T C w := by
    obtain ⟨hj₀,hK⟩ := mem_filter.mp hj
    exact mem_image_of_mem _ (rational_plan_label_mem hν hj₀ hK.2.1 hK.2.2.1)
  change (∑ j ∈ V, F j) =
    (∑ r ∈ rationalPlanGroups P U D T C w, ∑ j ∈ (V.filter K).filter (fun j => g j=r), F j)+
      ∑ j ∈ V.filter (fun j => ¬K j), F j
  rw [sum_fiberwise_of_maps_to hMap F,sum_filter_add_sum_filter_not]

end KAM.III
