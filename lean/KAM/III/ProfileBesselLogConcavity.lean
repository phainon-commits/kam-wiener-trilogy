import KAM.III.ProfileBesselConcavity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Strict log-concavity of the positive part of the one-harmonic objective. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip Set

theorem cosine_score_pos {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.35) :
    0 < B 1 (cosinePhase z) := by
  let f := phaseExp (cosinePhase z)
  let g := fun _ : ℝ => (1:ℂ)
  have hf : Continuous f := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (cosinePhase z).continuous).mul continuous_const)
  have he (x : ℝ) : ‖f x-g x‖ ≤ z := by
    have h := radians_lipschitz ((cosinePhase z).val x) 0
    rw [sub_zero] at h
    have ht : |(cosinePhase z).val x| ≤ z := by
      rw [cosinePhase_val,abs_mul,abs_of_nonneg hz]
      exact (mul_le_mul_of_nonneg_left (harmonic_abs_le x) hz).trans_eq (mul_one _)
    exact (by simpa [f,g,phaseExp] using h.trans ht)
  have hg : Continuous g := continuous_const
  have h := coeff_perturb hf hg z he 0
  have h0 : unitCoeff g 0 = 1 := by simp [unitCoeff,g]
  rw [h0] at h
  have h₀ := norm_sub_norm_le (1:ℂ) (unitCoeff f 0)
  rw [norm_one,norm_sub_rev] at h₀
  have h₁ : 0 < ‖unitCoeff f 0‖ := by linarith only [h,h₀,hz']
  have hdom (j : ℤ) : w j*‖unitCoeff f (j-1)‖ ≤ w j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (coeff_bound (fun x => (phaseExp_norm (cosinePhase z) x).le) (j-1)) (weight_nonneg j)
  have hs := weight_summable.of_nonneg_of_le
    (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)) hdom
  have hlow := hs.le_tsum 1 (fun j _ => mul_nonneg (weight_nonneg _) (norm_nonneg _))
  change w 1*‖unitCoeff f (1-1)‖ ≤ B 1 (cosinePhase z) at hlow
  rw [sub_self] at hlow
  exact (mul_pos (Certificate.phase_weight_pos 1) h₁).trans_le hlow

theorem cosine_objective_log_concave {T : ℝ} (hT : 0 < T) :
    StrictConcaveOn ℝ (Icc (0:ℝ) 0.35 ∩ Iio (T/(2*Real.pi)))
      (fun z => Real.log (objective T 1 (cosinePhase z))) := by
  let D := Icc (0:ℝ) 0.35 ∩ Iio (T/(2*Real.pi))
  let Bz := fun z => B 1 (cosinePhase z)
  let P := fun z => 1-2*Real.pi*z/T
  have hD : Convex ℝ D := (convex_Icc _ _).inter (convex_Iio _)
  have hB (z : ℝ) (hz : z ∈ D) : 0 < Bz z := cosine_score_pos hz.1.1 hz.1.2
  have hP (z : ℝ) (hz : z ∈ D) : 0 < P z := by
    have h := (lt_div_iff₀ (show 0 < 2*Real.pi by positivity)).mp hz.2
    exact sub_pos.mpr ((div_lt_one₀ hT).2 (by linarith))
  have hobj (z : ℝ) (hz : z ∈ D) :
      Real.log (objective T 1 (cosinePhase z)) = Real.log (P z)+Real.log (Bz z) := by
    unfold objective
    rw [cosine_cost,abs_of_nonneg hz.1.1]
    have he : penalty T z = P z := max_eq_left (hP z hz).le
    rw [he,Real.log_mul (hP z hz).ne' (hB z hz).ne']
  refine ⟨hD,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hmix := hD hx hy ha.le hb.le hab
  dsimp only [smul_eq_mul] at hmix ⊢
  have hPmix : P (a*x+b*y) = a*P x+b*P y := by
    dsimp only [P]
    linear_combination -hab
  have hlp := strictConcaveOn_log_Ioi.concaveOn.2
    (show P x ∈ Ioi 0 from hP x hx) (show P y ∈ Ioi 0 from hP y hy) ha.le hb.le hab
  have hlb := strictConcaveOn_log_Ioi.concaveOn.2
    (show Bz x ∈ Ioi 0 from hB x hx) (show Bz y ∈ Ioi 0 from hB y hy) ha.le hb.le hab
  have hbs := cosine_score_strictConcave.2 hx.1 hy.1 hxy ha hb hab
  change a*Bz x+b*Bz y < Bz (a*x+b*y) at hbs
  have hbPos : 0 < a*Bz x+b*Bz y := add_pos (mul_pos ha (hB x hx)) (mul_pos hb (hB y hy))
  have him := Real.log_lt_log hbPos hbs
  simp only [smul_eq_mul] at hlp hlb
  rw [← hPmix] at hlp
  rw [hobj x hx,hobj y hy,hobj _ hmix]
  linarith only [hlp,hlb,him]

end KAM.III.Profile
