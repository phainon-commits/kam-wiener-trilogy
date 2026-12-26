import KAM.III.ProfileOnsetQuadratic
import KAM.III.ProfileLogEval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Continuity at every finite budget and convergence at the infinite budget. -/
noncomputable section
namespace KAM.III.Profile
open Filter Set
open scoped Topology

theorem profile_monoOn : MonotoneOn C (Ici 0) := by
  intro x hx y hy hxy
  by_cases h : x = 0
  · subst x
    rw [C,if_pos rfl]
    exact W_le_C hy
  · exact C_mono (lt_of_le_of_ne hx (Ne.symm h)) hxy

theorem profile_local_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |C y-C x| ≤ (mass/x)*|y-x| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (C_mono hx h))]
    have hh := C_diff hx h
    have hl : (y-x)/y ≤ (y-x)/x :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr h) hx h
    calc
      C y-C x ≤ mass*((y-x)/y) := by linarith only [hh]
      _ ≤ mass*((y-x)/x) := mul_le_mul_of_nonneg_left hl mass_nonneg
      _ = _ := by ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (C_mono hy h))]
    have hh := C_diff hy h
    calc
      -(C y-C x) ≤ mass*((x-y)/x) := by linarith only [hh]
      _ = _ := by ring

theorem profile_continuousOn : ContinuousOn C (Ici 0) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases h : x = 0
  · subst x
    refine ⟨onset,onset_pos,?_⟩
    intro y hy hdy
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hy] at hdy
    rw [(profile_onset_iff hy).mpr hdy.le,(profile_onset_iff le_rfl).mpr onset_pos.le,dist_self]
    exact hε
  · have hx₀ : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    let m := mass/x
    have hm : 0 ≤ m := div_nonneg mass_nonneg hx₀.le
    have hm' : 0 < m+1 := by linarith
    refine ⟨min (x/2) (ε/(m+1)),lt_min (by positivity) (div_pos hε hm'),?_⟩
    intro y hy hdy
    rw [Real.dist_eq] at hdy ⊢
    have hy₀ : 0 < y := by
      have h₀ := (abs_lt.mp (hdy.trans_le (min_le_left _ _))).1
      linarith
    have hsmall := (lt_div_iff₀ hm').1 (hdy.trans_le (min_le_right _ _))
    exact (profile_local_difference hx₀ hy₀).trans_lt (by
      change m*|y-x| < ε
      linarith only [hsmall,abs_nonneg (y-x)])

theorem profile_tendsto_K : Tendsto C atTop (𝓝 K) := by
  obtain ⟨M,hM,hm⟩ := profile_large_budget
  have hrate : Tendsto asymptoticRate atTop (𝓝 0) := by
    unfold asymptoticRate
    simpa only [neg_div] using tendsto_rpow_neg_atTop
      (show 0 < 3/(s+2) by norm_num [s,r])
  have hMrate : Tendsto (fun T : ℝ => M*asymptoticRate T) atTop (𝓝 0) := by
    simpa using hrate.const_mul M
  have hgap : Tendsto (fun T : ℝ => K-C T) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_ge_atTop 1).mono fun T hT => (hm T hT).1)
      ((eventually_ge_atTop 1).mono fun T hT => (hm T hT).2) hMrate
  have hconst : Tendsto (fun _ : ℝ => K) atTop (𝓝 K) := tendsto_const_nhds
  simpa only [sub_sub_cancel,sub_zero] using hconst.sub hgap

end KAM.III.Profile
