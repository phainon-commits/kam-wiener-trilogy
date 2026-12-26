import KAM.III.ProfileDual

/-! Attainment of the phase dual by compactness and uniform summability. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set Filter

abbrev PhaseChoices := (j : ℤ) → Metric.sphere (0:ℂ) (w j)

def phaseChoicesSeq (u : PhaseChoices) (j : ℤ) : ℂ := u j

theorem phaseChoicesSeq_norm (u : PhaseChoices) (j : ℤ) :
    ‖phaseChoicesSeq u j‖ = w j := by
  exact mem_sphere_zero_iff_norm.mp (u j).property

instance (j : ℤ) : CompactSpace (Metric.sphere (0:ℂ) (w j)) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

def standardChoices : PhaseChoices := fun j => ⟨(w j:ℂ), by
  simp [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg j)]⟩

theorem continuous_dualEval :
    Continuous (fun z : PhaseChoices × ℝ => eval (phaseChoicesSeq z.1) z.2) := by
  unfold eval
  refine continuous_tsum (u:=w) (fun j => ?_) weight_summable (fun j z => ?_)
  · have hj : Continuous (fun u : PhaseChoices => phaseChoicesSeq u j) :=
      continuous_subtype_val.comp (continuous_apply j : Continuous (fun u : PhaseChoices => u j))
    exact (hj.comp continuous_fst).mul ((wave_continuous j).comp continuous_snd)
  · simp [wave_real,phaseChoicesSeq_norm]

theorem continuous_dualVal : Continuous (fun u : PhaseChoices => dualVal (phaseChoicesSeq u)) := by
  unfold dualVal
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_dualEval.norm

theorem dual_maximum :
    ∃ u : ℤ → ℂ, (∀ j, ‖u j‖ = w j) ∧ K = dualVal u := by
  obtain ⟨u,_,hmax⟩ := isCompact_univ.exists_isMaxOn
    (⟨standardChoices,mem_univ _⟩ : (Set.univ : Set PhaseChoices).Nonempty)
    continuous_dualVal.continuousOn
  refine ⟨phaseChoicesSeq u,phaseChoicesSeq_norm u,?_⟩
  apply le_antisymm
  · rw [duality]
    refine csSup_le ⟨_,⟨phaseChoicesSeq u,phaseChoicesSeq_norm u,rfl⟩⟩ ?_
    rintro _ ⟨v,hv,rfl⟩
    let v' : PhaseChoices := fun j => ⟨v j, by simpa [Metric.mem_sphere,dist_zero_right] using hv j⟩
    exact hmax (mem_univ v')
  · exact dual_le_K (fun j => (phaseChoicesSeq_norm u j).le)

end KAM.III.Profile
