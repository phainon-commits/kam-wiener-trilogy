import KAM.III.ProfileSmallSharp
import KAM.III.ProfileQuadraticBand
import KAM.III.ProfileDerivative
import KAM.III.ProfileCertificateNormalize

/-! A real first harmonic is a translated cosine of the same cost. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

theorem phase_translation_coeff {f : ℝ → ℂ} (hp : Function.Periodic f 1) (y : ℝ) (j : ℤ) :
    unitCoeff (fun x => f (x+y)) j = wave j y * unitCoeff f j := by
  let F := fun x : ℝ => f x*wave (-j) x
  have hF : Function.Periodic F 1 := fun x => by
    simp only [F,hp x,Complex.ofReal_add,Complex.ofReal_one,KAM.II.wave_period_lag]
  have he (x : ℝ) : f (x+y)*wave (-j) x = wave j y*F (x+y) := by
    unfold F
    have hsplit : wave (-j) ((x+y:ℝ):ℂ) = wave (-j) x*wave (-j) y := by
      rw [Complex.ofReal_add]
      simp only [wave,mul_add,Complex.exp_add]
    rw [hsplit]
    have h : wave j y*wave (-j) y = 1 := by
      rw [← wave_add,add_neg_cancel,wave_zero_mode]
    linear_combination (f (x+y)*wave (-j) x)*h.symm
  unfold unitCoeff
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right,zero_add,
    add_comm (1:ℝ),hF.intervalIntegral_add_eq y 0,zero_add]

theorem first_harmonic_translate {p : Phase} (hp : FirstHarmonic p) :
    ∃ y : ℝ, ∀ x : ℝ, p.val x = (cosinePhase p.cost).val (x+y) := by
  obtain ⟨y,hy⟩ := Certificate.unit_is_wave (polar_norm (p.seq 1))
  have hbase : (((p.cost/2:ℝ):ℂ)*wave 1 y) = p.seq 1 := by
    rw [first_cost hp,show (2*‖p.seq 1‖/2:ℝ) = ‖p.seq 1‖ by ring,hy]
    by_cases h : p.seq 1 = 0
    · simp [h]
    · rw [polar,if_neg h]
      field_simp [show (‖p.seq 1‖:ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr h]
  have hs (j : ℤ) : p.seq j = (cosinePhase p.cost).seq j * wave j y := by
    change p.seq j = cosineSeq p.cost j*wave j y
    by_cases hj : j = 1
    · subst j
      simpa [cosineSeq] using hbase.symm
    by_cases hj' : j = -1
    · subst j
      simp only [cosineSeq,or_true,if_true]
      rw [p.real 1,← hbase,map_mul,Complex.conj_ofReal,wave_conjugate]
    · simp [cosineSeq,hj,hj',hp j hj' hj]
  refine ⟨y,fun x => ?_⟩
  unfold Phase.val
  congr 1
  unfold eval
  apply tsum_congr
  intro j
  rw [hs,Complex.ofReal_add]
  simp only [wave,mul_add,Complex.exp_add]
  ring

theorem first_harmonic_score {p : Phase} (hp : FirstHarmonic p) (b : ℤ) :
    B b p = B b (cosinePhase p.cost) := by
  obtain ⟨y,hy⟩ := first_harmonic_translate hp
  unfold B
  apply tsum_congr
  intro j
  have he : phaseExp p = fun x => phaseExp (cosinePhase p.cost) (x+y) := by
    funext x
    unfold phaseExp
    rw [hy]
  rw [he,phase_translation_coeff (phase_exp_periodic _) y,norm_mul,wave_real,one_mul]

theorem small_budget_cosine_max {T : ℝ} (hT : 0 < T) (hT' : T ≤ 40) (hK : K ≤ 7.241) :
    ∃ z ∈ Set.Ico (0:ℝ) 0.35, C T = objective T 1 (cosinePhase z) ∧
      ∀ y ∈ Set.Icc (0:ℝ) 0.35, objective T 1 (cosinePhase y) ≤ objective T 1 (cosinePhase z) := by
  obtain ⟨b,p,_,_,hp⟩ := profile_attained hT
  obtain ⟨hb,hz,hv⟩ := small_budget_sharp_amplitude hT hT' hK b p hp
  subst b
  have he : C T = objective T 1 (cosinePhase p.cost) := by
    rw [hp,objective,objective,cosine_cost,abs_of_nonneg p.cost_nonneg,
      first_harmonic_score (first_harmonic_of_vanish hv)]
  exact ⟨p.cost,⟨p.cost_nonneg,hz⟩,he,fun y _ => he ▸ objective_le hT 1 (cosinePhase y)⟩

end KAM.III.Profile
