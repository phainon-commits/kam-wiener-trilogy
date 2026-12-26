import KAM.III.PairLoudCoordinate
import KAM.III.PairLoudDividedProfile

noncomputable section
namespace KAM.III.History.LoudPhase
open Set Filter MeasureTheory
open scoped Topology

def expMoment (n : ℕ) (v : ℝ) : ℝ :=
  2*(∫ t in (0:ℝ)..1, (1-t)*t^n*Real.exp (v*t))

theorem expMoment_zero (v : ℝ) : expMoment 0 v=expSecondQuotient v := by
  simp [expMoment,expSecondQuotient]

theorem expMoment_nonneg (n : ℕ) (v : ℝ) : 0 ≤ expMoment n v := by
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_)
  have hl : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have ht' : 0 ≤ t := ht.1
  positivity

theorem expMoment_deriv (n : ℕ) (v : ℝ) : HasDerivAt (expMoment n) (expMoment (n+1) v) v := by
  let F := fun v t : ℝ => (1-t)*t^n*Real.exp (v*t)
  let G := fun v t : ℝ => (1-t)*t^(n+1)*Real.exp (v*t)
  let S := Metric.ball v 1
  have hF (u : ℝ) : Continuous (F u) := by unfold F; fun_prop
  have hG (u : ℝ) : Continuous (G u) := by unfold G; fun_prop
  have hSub : S ∈ 𝓝 v := Metric.ball_mem_nhds v zero_lt_one
  have hC : ∀ t ∈ Ioc (0:ℝ) 1, ∀ u ∈ S, ‖G u t‖ ≤ Real.exp (|v|+1) := by
    intro t ht u hu
    have hu' : |u-v| < 1 := by simpa only [S,Metric.mem_ball,Real.dist_eq] using hu
    have hu'' : |u| ≤ |v|+1 := by
      have h := abs_sub_le u v 0
      rw [sub_zero,sub_zero] at h
      linarith only [h,hu']
    have ht₀ : 0 ≤ t := ht.1.le
    have ht₁ : t ≤ 1 := ht.2
    have hG₀ : 0 ≤ G u t := by
      unfold G
      have h := sub_nonneg.mpr ht₁
      positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hG₀]
    have hPow : (1-t)*t^(n+1) ≤ 1 := mul_le_one₀ (by linarith only [ht₀])
      (by positivity) (pow_le_one₀ ht₀ ht₁)
    refine (mul_le_of_le_one_left (Real.exp_nonneg _) hPow).trans (Real.exp_monotone ?_)
    have H : u*t ≤ |u| *t := mul_le_mul_of_nonneg_right (le_abs_self u) ht₀
    exact H.trans ((mul_le_of_le_one_right (abs_nonneg _) ht₁).trans hu'')
  have hder (t u : ℝ) : HasDerivAt (fun v => F v t) (G u t) u := by
    have hline : HasDerivAt (fun v : ℝ => v*t) t u := by simpa using (hasDerivAt_id u).mul_const t
    have hd := ((Real.hasDerivAt_exp (u*t)).comp u hline).const_mul ((1-t)*t^n)
    have hEq : (1-t)*t^n*(Real.exp (u*t)*t) = G u t := by unfold G; rw [pow_succ]; ring
    rw [← hEq]
    exact hd
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=(0:ℝ)) (b:=1) (μ:=volume) (F:=F) (F':=G) hSub
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable) ((hF v).intervalIntegrable _ _)
    (hG v).aestronglyMeasurable
    (ae_of_all _ (fun t ht => hC t (by simpa using ht)))
    ((continuous_const : Continuous (fun _ : ℝ => Real.exp (|v|+1))).intervalIntegrable _ _)
    (ae_of_all _ (fun t _ u _ => hder t u))
  exact H.2.const_mul 2

theorem expMoment_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (expMoment n) := by
  apply contDiff_infty.mpr
  intro q
  induction q generalizing n with
  | zero => exact contDiff_zero.mpr (show Differentiable ℝ (expMoment n) from
      fun v => (expMoment_deriv n v).differentiableAt).continuous
  | succ q ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨fun v => (expMoment_deriv n v).differentiableAt,by simp,
      by rw [show deriv (expMoment n)=expMoment (n+1) from funext (fun v => (expMoment_deriv n v).deriv)]
         exact ih (n+1)⟩

end KAM.III.History.LoudPhase
