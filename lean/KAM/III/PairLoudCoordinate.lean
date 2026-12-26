import KAM.III.PairLoudRows
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace KAM.III.History.LoudPhase
open Set MeasureTheory

def expSecondQuotient (v : ℝ) : ℝ := 2*(∫ t in (0:ℝ)..1, (1-t)*Real.exp (v*t))

theorem expSecondQuotient_formula {v : ℝ} (hv : v ≠ 0) :
    expSecondQuotient v = 2*(Real.exp v-1-v)/v^2 := by
  let F (t : ℝ) := (1-t)*Real.exp (v*t)/v + Real.exp (v*t)/v^2
  have he (t : ℝ) : HasDerivAt (fun t => Real.exp (v*t)) (Real.exp (v*t)*v) t := by
    simpa only [Function.comp_apply,id_eq,mul_one] using! (Real.hasDerivAt_exp (v*t)).comp t ((hasDerivAt_id t).const_mul v)
  have hf (t : ℝ) : HasDerivAt F ((1-t)*Real.exp (v*t)) t := by
    have hEq : ((-1:ℝ)*Real.exp (v*t)+(1-t)*(Real.exp (v*t)*v))/v+
        Real.exp (v*t)*v/v^2 = (1-t)*Real.exp (v*t) := by
      field_simp
      ring
    rw [← hEq]
    simpa only [F,Pi.mul_apply,Pi.add_apply,id_eq] using!
      ((((hasDerivAt_id t).const_sub 1).mul (he t)).div_const v).add ((he t).div_const (v^2))
  have hC : Continuous (fun t : ℝ => (1-t)*Real.exp (v*t)) := by fun_prop
  unfold expSecondQuotient
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hC.intervalIntegrable _ _)]
  simp only [F,sub_self,zero_mul,one_mul,mul_one,mul_zero,Real.exp_zero,div_eq_mul_inv,zero_add,zero_mul]
  field_simp
  ring

theorem expSecondQuotient_bounds (v : ℝ) :
    Real.exp (-|v|) ≤ expSecondQuotient v ∧ expSecondQuotient v ≤ Real.exp |v| := by
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : -|v| ≤ v*t ∧ v*t ≤ |v| := by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  have hf (c : ℝ) : (∫ t in (0:ℝ)..1, (1-t)*c) = c/2 := by
    have H (t : ℝ) : HasDerivAt (fun t : ℝ => (t-t^2/2)*c) ((1-t)*c) t := by
      have hh : HasDerivAt (fun t : ℝ => (t-t^2/2)*c) ((1-2*t/2)*c) t := by
        simpa only [Pi.sub_apply,Pi.pow_apply,id_eq,show (2:ℕ)-1=1 by decide,pow_one,mul_one,
          Nat.cast_ofNat] using!
          ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).mul_const c
      rwa [show (1-2*t/2)*c=(1-t)*c by ring] at hh
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
      ((by fun_prop : Continuous (fun t : ℝ => (1-t)*c)).intervalIntegrable _ _)]
    ring
  have hcont : Continuous (fun t : ℝ => (1-t)*Real.exp (v*t)) := by fun_prop
  constructor
  · have hh := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
      ((by fun_prop : Continuous (fun t : ℝ => (1-t)*Real.exp (-|v|))).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
      (fun t ht => mul_le_mul_of_nonneg_left (Real.exp_monotone (hm _ ht).1) (sub_nonneg.mpr ht.2))
    rw [hf] at hh
    unfold expSecondQuotient
    linarith only [hh]
  · have hh := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one (hcont.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => (1-t)*Real.exp |v|)).intervalIntegrable _ _)
      (fun t ht => mul_le_mul_of_nonneg_left (Real.exp_monotone (hm _ ht).2) (sub_nonneg.mpr ht.2))
    rw [hf] at hh
    unfold expSecondQuotient
    linarith only [hh]

def stationaryCoordinate (η y₀ y : ℝ) : ℝ :=
  (y-y₀)*Real.sqrt (expSecondQuotient (η*(y-y₀)))

theorem stationaryCoordinate_sq {η y₀ y : ℝ} (hη : η ≠ 0) :
    stationaryCoordinate η y₀ y ^2 = 2*(Real.exp (η*(y-y₀))-1-η*(y-y₀))/η^2 := by
  by_cases hy : y=y₀
  · simp [hy,stationaryCoordinate]
  have hd := sub_ne_zero.mpr hy
  unfold stationaryCoordinate
  rw [mul_pow,Real.sq_sqrt ((Real.exp_pos _).le.trans (expSecondQuotient_bounds _).1),
    expSecondQuotient_formula (mul_ne_zero hη hd),mul_pow]
  field_simp

end KAM.III.History.LoudPhase
