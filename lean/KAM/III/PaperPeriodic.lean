import KAM.III.ProfileDualMax

/-! A periodic optimizer for the measurable-field functional of the paper. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set

open scoped ComplexConjugate

/-- The unrestricted measurable supremum is attained by a periodic function
whose modulus is one even at the zeros of the maximizing dual series. -/
theorem K_periodic_maximum :
    ∃ f : ℝ → ℂ, Measurable f ∧ Function.Periodic f 1 ∧ (∀ x, ‖f x‖ = 1) ∧
      weightedScore f = K := by
  obtain ⟨u,hu,hK⟩ := dual_maximum
  have hu' : ∀ j, ‖u j‖ ≤ w j := fun j => (hu j).le
  let f : ℝ → ℂ := fun x => polar (eval u x)
  have hc := (dual_mem hu').continuous_eval le_rfl
  have hf : Measurable f := measurable_const.piecewise (hc.measurable (measurableSet_singleton (0:ℂ)))
    (hc.measurable.div (Complex.continuous_ofReal.comp hc.norm).measurable)
  have ht : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1 :=
    Filter.Eventually.of_forall fun _ => (polar_norm _).le
  refine ⟨f,hf,?_,fun x => polar_norm _,le_antisymm ?_ ?_⟩
  · intro x
    simp only [f,Complex.ofReal_add,Complex.ofReal_one,eval_periodic]
  · exact le_csSup weightedScore_bdd ⟨f,⟨hf,ht⟩,rfl⟩
  · have hpair := pair_tsum hu' hf ht
    have hp := hpair.tsum_eq
    simp_rw [f,polar_mul_conj] at hp
    have he : ∫ x in (0:ℝ)..1, (‖eval u x‖:ℂ) = (dualVal u:ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm (hc.norm.intervalIntegrable _ _)
    rw [he] at hp
    calc
      K = dualVal u := hK
      _ = ‖(dualVal u:ℂ)‖ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
        exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
      _ = ‖∑' j, conj (u j)*unitCoeff f j‖ := by rw [hp]
      _ ≤ ∑' j, ‖conj (u j)*unitCoeff f j‖ := norm_tsum_le_tsum_norm hpair.summable.norm
      _ = weightedScore f := by simp only [weightedScore,norm_mul,Complex.norm_conj,hu]

/-- The interval presentation and the periodic presentation give the same constant. -/
theorem K_eq_periodic :
    K = sSup (weightedScore '' {f : ℝ → ℂ | Measurable f ∧ Function.Periodic f 1 ∧
      ∀ᵐ x ∂volume, ‖f x‖ ≤ 1}) := by
  have sub : weightedScore '' {f : ℝ → ℂ | Measurable f ∧ Function.Periodic f 1 ∧
      ∀ᵐ x ∂volume, ‖f x‖ ≤ 1} ⊆ weightedScore '' {f : ℝ → ℂ | Measurable f ∧
      ∀ᵐ x ∂volume, ‖f x‖ ≤ 1} := by
    rintro _ ⟨g,⟨hm,_,hg⟩,rfl⟩
    exact ⟨g,⟨hm,hg⟩,rfl⟩
  obtain ⟨f,hf,hp,hn,he⟩ := K_periodic_maximum
  have ha : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1 := Filter.Eventually.of_forall fun x => (hn x).le
  have hmem : K ∈ weightedScore '' {g : ℝ → ℂ | Measurable g ∧ Function.Periodic g 1 ∧
      ∀ᵐ x ∂volume, ‖g x‖ ≤ 1} := ⟨f,⟨hf,hp,ha⟩,he⟩
  exact le_antisymm (le_csSup (weightedScore_bdd.mono sub) hmem)
    (csSup_le ⟨_,hmem⟩ fun _ hy => le_csSup weightedScore_bdd (sub hy))

end KAM.III.Profile
