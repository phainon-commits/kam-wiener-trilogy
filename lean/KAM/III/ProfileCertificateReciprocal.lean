import KAM.III.ProfileCertificateUpper
import KAM.I.StripPower
import KAM.III.ProfilePowers

/-! Geometric truncation of the reciprocal multiplier. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

def reciprocalInputSeq : Seq := spike 0 1-multiplierSeq

theorem reciprocalInput_mem : Mem 0 reciprocalInputSeq := by
  have h : Mem 0 (spike 0 (1:ℂ)) := by
    apply summable_of_ne_finset_zero (s:=({0}:Finset ℤ))
    intro j hj
    simp [KAM.I.Strip.mass,spike,show j ≠ 0 by simpa using hj]
  exact (h.sub multiplierSeq_mem).1

theorem reciprocalInput_eval (x : ℝ) :
    eval reciprocalInputSeq x = ((1-multiplier x:ℝ):ℂ) := by
  have h : Mem 0 (spike 0 (1:ℂ)) := by
    apply summable_of_ne_finset_zero (s:=({0}:Finset ℤ))
    intro j hj
    simp [KAM.I.Strip.mass,spike,show j ≠ 0 by simpa using hj]
  unfold reciprocalInputSeq
  rw [h.eval_sub multiplierSeq_mem (z:=x) (by simp),eval_spike,multiplier_seq_eval]
  simp

theorem reciprocalInput_size : size 0 reciprocalInputSeq = multiplierDeviation := by
  let f := fun j : ℤ => ‖reciprocalInputSeq j‖
  have hf : Summable f := reciprocalInput_mem.abs_summable le_rfl
  have hval {j : ℤ} (hj : j ≠ 0) : f j = (p j.natAbs:ℝ) := by
    have hn : 0 ≤ (p j.natAbs:ℝ) := by exact_mod_cast p_nonneg j.natAbs
    simp only [f,reciprocalInputSeq,Pi.sub_apply,spike,if_neg hj,zero_sub,norm_neg,
      multiplierSeq,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  have hE : Function.Even f := by
    intro j
    by_cases h : j = 0
    · subst j; simp
    rw [hval (neg_ne_zero.mpr h),hval h,Int.natAbs_neg]
  have h0 : f 0 = 0 := by simp [f,reciprocalInputSeq,spike,multiplierSeq,p_zero]
  rw [← l1_eq_size]
  change (∑' j, f j) = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hE hf,h0,zero_add,
    tsum_pnat_eq_tsum_succ (f:=fun n : ℕ => f (n:ℤ)),two_nsmul]
  have he (n : ℕ) : f ((n+1:ℕ):ℤ) = (p (n+1):ℝ) := by
    rw [hval (by omega),Int.natAbs_natCast]
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range 12) (fun n hn => ?_)]
  · unfold multiplierDeviation; ring
  · rw [p_outside (by simpa using hn),Rat.cast_zero]

theorem multiplier_reciprocal_truncation (N : ℕ) :
    multiplierReciprocalIntegral ≤
      (∑ n ∈ Finset.range N, (power reciprocalInputSeq n 0).re) +
        multiplierDeviation^N/(1-multiplierDeviation) := by
  let D := multiplierDeviation
  let R := D^N/(1-D)
  have hD : 0 ≤ D := by unfold D; rw [multiplier_deviation]; norm_num
  have hD' : 0 < 1-D := by unfold D; rw [multiplier_deviation]; norm_num
  have hpoint (x : ℝ) :
      (multiplier x)⁻¹ ≤ (∑ n ∈ Finset.range N, (1-multiplier x)^n)+R := by
    let t := 1-multiplier x
    have ht : |t| ≤ D := by
      change |1-multiplier x| ≤ _
      rw [abs_sub_comm]
      exact multiplier_bound x
    have hg (n : ℕ) : (1-t)*(∑ j ∈ Finset.range n, t^j) = 1-t^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,mul_add,ih,pow_succ]; ring
    have hq := multiplier_positive x
    have hqD : 1-D ≤ multiplier x := by
      have h := (abs_le.mp ht).2
      dsimp [t] at h
      linarith
    have herr : t^N/(multiplier x) ≤ R := by
      unfold R
      refine (div_le_div_of_nonneg_right ?_ hq.le).trans
        (div_le_div_of_nonneg_left (by positivity) hD' hqD)
      exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht _)
    have he : (multiplier x)⁻¹ - (∑ n ∈ Finset.range N, t^n) = t^N/(multiplier x) := by
      have h := hg N
      have hc : 1-t = multiplier x := by dsimp [t]; ring
      rw [hc] at h
      field_simp [hq.ne']
      linarith only [h]
    change (multiplier x)⁻¹ ≤ (∑ n ∈ Finset.range N, t^n)+R
    linarith only [he,herr]
  have hC : Continuous (fun x => (multiplier x)⁻¹) :=
    multiplier_continuous.inv₀ (fun x => (multiplier_positive x).ne')
  have hP (n : ℕ) : Continuous (fun x => (1-multiplier x)^n) :=
    (continuous_const.sub multiplier_continuous).pow n
  have hi := intervalIntegral.integral_mono_on (a:=(0:ℝ)) (b:=1) (μ:=volume)
    zero_le_one (hC.intervalIntegrable _ _)
    (((continuous_finsetSum _ fun n _ => hP n).add continuous_const).intervalIntegrable _ _)
    (fun x _ => hpoint x)
  have hterm (n : ℕ) : (∫ x in (0:ℝ)..1, (1-multiplier x)^n) =
      (power reciprocalInputSeq n 0).re := by
    have hh := (reciprocalInput_mem.power_bound le_rfl n).1.fourier le_rfl 0
    have he (x : ℝ) :
        eval (power reciprocalInputSeq n) x*conj (wave 0 x) =
          (((1-multiplier x)^n:ℝ):ℂ) := by
      rw [wave_zero_mode,map_one,mul_one,
        reciprocalInput_mem.eval_power (z:=x) (by simp) n, reciprocalInput_eval,Complex.ofReal_pow]
    simp_rw [he] at hh
    rw [show (∫ x in (0:ℝ)..1, (((1-multiplier x)^n:ℝ):ℂ)) =
      Complex.ofReal (∫ x in (0:ℝ)..1, (1-multiplier x)^n) from
      Complex.ofRealCLM.intervalIntegral_comp_comm ((hP n).intervalIntegrable _ _)] at hh
    rw [← hh,Complex.ofReal_re]
  unfold multiplierReciprocalIntegral
  refine hi.trans_eq ?_
  change (∫ x in (0:ℝ)..1, (∑ n ∈ Finset.range N, (1-multiplier x)^n)+R) = _
  rw [intervalIntegral.integral_add (f:=fun x => ∑ n ∈ Finset.range N, (1-multiplier x)^n)
    (g:=fun _ => R) ((continuous_finsetSum _ fun n _ => hP n).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun n _ => (hP n).intervalIntegrable _ _)]
  simp [hterm,R,D,intervalIntegral.integral_const]

end KAM.III.Profile.Certificate



