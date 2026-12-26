import KAM.I.JetFourier
import KAM.I.Wiener
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Weighted absolute summability of the modes of a smooth periodic function.
The derivative identity includes frequency zero. -/
noncomputable section
namespace KAM.I.Smooth
open Strip
open scoped ContDiff

def coeff (g : ℝ → ℂ) (k : ℤ) : ℂ := ∫ x in (0:ℝ)..1, wave (-k) x * g x

variable {g : ℝ → ℂ}

theorem periodic_deriv (hp : Function.Periodic g 1) : Function.Periodic (deriv g) 1 := by
  intro x
  rw [← deriv_comp_add_const,show (fun y => g (y+1)) = g from funext hp]

theorem coeff_deriv (hg : ContDiff ℝ ∞ g) (hp : Function.Periodic g 1) (k : ℤ) :
    coeff (deriv g) k = mode k * coeff g k := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hg
  have hw (x : ℝ) : HasDerivAt (fun y : ℝ => wave (-k) y) (mode (-k)*wave (-k) x) x := by
    have ht := ((hasDerivAt_id' (x:ℂ)).const_mul (mode (-k))).cexp
    rw [mul_one] at ht
    rw [mul_comm]
    exact ht.comp_ofReal
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 1) (u' := fun x => mode (-k)*wave (-k) x) (v' := deriv g)
    (fun x _ => hw x) (fun x _ => (hd x).hasDerivAt)
    ((continuous_const.mul (wave_continuous (-k))).intervalIntegrable _ _)
    (hc.continuous.intervalIntegrable _ _)
  have hh : g 1 = g 0 := by simpa using hp 0
  have hn : mode (-k) = -mode k := by simp [mode]
  unfold coeff
  rw [he]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul,hh,hn]
  simp

theorem decay (hg : ContDiff ℝ ∞ g) (hp : Function.Periodic g 1) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℤ, |(k:ℝ)|^n * ‖coeff g k‖ ≤ M := by
  induction n generalizing g with
  | zero =>
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0:ℝ) 1) hg.continuous.continuousOn
    refine ⟨M,(norm_nonneg _).trans (hM 0 (by simp)),fun k => ?_⟩
    rw [pow_zero,one_mul]
    have hb (x : ℝ) (hx : x ∈ Set.uIoc (0:ℝ) 1) : ‖wave (-k) x * g x‖ ≤ M := by
      rw [norm_mul,wave_real,one_mul]
      have ht := Set.uIoc_subset_uIcc hx
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hM x ht
    simpa [coeff] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  | succ n ih =>
    obtain ⟨M,hM,h⟩ := ih (contDiff_infty_iff_deriv.mp hg).2 (periodic_deriv hp)
    refine ⟨M,hM,fun k => ?_⟩
    specialize h k
    rw [coeff_deriv hg hp, norm_mul, norm_mode] at h
    rw [pow_succ,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _)
        (show 1 ≤ 2 * Real.pi by linarith [Real.two_le_pi])) (norm_nonneg _))
      (by positivity)) h

theorem moments (hg : ContDiff ℝ ∞ g) (hp : Function.Periodic g 1) (hz : coeff g 0 = 0)
    (n : ℕ) : Wiener.Mem (Wiener.weight (n:ℝ)) (coeff g) := by
  obtain ⟨M,_,h⟩ := decay hg hp (n+2)
  have hd := (Real.summable_one_div_int_pow.mpr (show 1 < 2 by decide)).mul_left M
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Wiener.weight_pos _ k).le
    (norm_nonneg _)) ?_ hd
  intro k
  by_cases hk : k = 0
  · simp [hk,hz]
  have ha : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [Wiener.weight,max_eq_right ha,Real.rpow_natCast,← sq_abs,mul_one_div,
    le_div_iff₀ (by positivity)]
  specialize h k
  rw [pow_add] at h
  exact le_trans (le_of_eq (by ring)) h

end KAM.I.Smooth
