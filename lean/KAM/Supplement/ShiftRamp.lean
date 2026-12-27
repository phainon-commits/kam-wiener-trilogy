import KAM.Supplement.ShiftKernel
import KAM.III.ProfileSawMean

/-! A positive-kernel convolution preserves real jets and the affine part of the ramp. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Packet KAM.III KAM.III.Profile
open Finset MeasureTheory Set Filter
open scoped ComplexConjugate Topology ContDiff

theorem shift_period_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hP : Function.Periodic F 1) (a : ℝ) :
    (∫ x in a..a+1, F x) = ∫ x in (0:ℝ)..1, F x := by
  simpa only [zero_add] using hP.intervalIntegral_add_eq a 0

def shiftRamp (ε : ℝ) (n : ℕ) (j : ℤ) : ℂ :=
  (shiftKernelWeight n j:ℂ)*unitCoeff (fun x => (smoothSaw ε x:ℂ)) j

theorem shiftRamp_support (ε : ℝ) {n : ℕ} {j : ℤ} (hj : n < j.natAbs) : shiftRamp ε n j=0 := by
  simp only [shiftRamp,shiftKernelWeight_support hj,Complex.ofReal_zero,zero_mul]

theorem shift_finite_mem {n : ℕ} {f : Strip.Seq} (hf : ∀ j, n < j.natAbs → f j=0) (ρ : ℝ) : Mem ρ f := by
  apply summable_of_ne_finset_zero (s:=Wiener.indices n)
  intro j hj
  unfold Strip.mass
  rw [hf _ (not_le.mp (fun h => hj ((Wiener.mem_indices _ _).mpr h))),norm_zero,mul_zero]

theorem shiftRamp_mem (ε : ℝ) (n : ℕ) (ρ : ℝ) : Mem ρ (shiftRamp ε n) :=
  shift_finite_mem (fun _ => shiftRamp_support ε) ρ

theorem shiftRamp_zero {ε : ℝ} (hε : 0 < ε) (n : ℕ) : shiftRamp ε n 0=0 := by
  simp only [shiftRamp,shiftKernelWeight_zero,Complex.ofReal_one,one_mul,unitCoeff,wave_zero_mode,
    neg_zero,mul_one]
  rw [intervalIntegral.integral_ofReal,smoothSaw_zero_mean hε,Complex.ofReal_zero]

theorem shiftRamp_eval_complex {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : ℝ) :
    eval (shiftRamp ε n) x = (∫ y in (-1/2:ℝ)..1/2, shiftKernel n y*smoothSaw ε (x-y) : ℝ) := by
  have hSaw := (smoothSaw_smooth hε 0).continuous
  have hRow (j : ℤ) : (∫ y in (-1/2:ℝ)..1/2, wave j y*(smoothSaw ε (x-y):ℂ)) =
      wave j x*unitCoeff (fun y => (smoothSaw ε y:ℂ)) j := by
    let f (y : ℝ) := (smoothSaw ε y:ℂ)*wave (-j) y
    have hP : Function.Periodic f 1 := by
      intro y
      unfold f
      rw [smoothSaw_periodic,Complex.ofReal_add,Complex.ofReal_one,wave_translate,wave_one,mul_one]
    have hEq (y : ℝ) : wave j y*(smoothSaw ε (x-y):ℂ)=wave j x*f (x-y) := by
      unfold f
      have he : wave j x*wave (-j) (x-y:ℝ)=wave j y := by
        unfold wave
        rw [← Complex.exp_add]
        congr 1
        unfold mode
        push_cast
        ring
      rw [← he]
      ring
    simp_rw [hEq]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left,
      show x-(-1/2)=x-1/2+1 by ring,shift_period_integral hP,unitCoeff]
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [Complex.ofReal_mul,shiftKernel_expand,Finset.sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finsetSum (f:=fun j y =>
      (shiftKernelWeight n j:ℂ)*(wave j y*(smoothSaw ε (x-y):ℂ)))
    (fun j _ => (continuous_const.mul ((wave_continuous j).mul
      (Complex.continuous_ofReal.comp (hSaw.comp (continuous_const.sub continuous_id))))).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,hRow]
  unfold eval
  rw [tsum_eq_sum (s:=Wiener.indices n)]
  · apply Finset.sum_congr rfl
    intro j _
    unfold shiftRamp
    ring
  · intro j hj
    rw [shiftRamp_support ε (not_le.mp fun h => hj ((Wiener.mem_indices _ _).mpr h)),zero_mul]

theorem shiftRamp_real {ε : ℝ} (hε : 0 < ε) (n : ℕ) : RealSeq (shiftRamp ε n) :=
  (shiftRamp_mem ε n 0).real_of_eval le_rfl fun x => by
    rw [shiftRamp_eval_complex hε,Complex.ofReal_re]

theorem shiftKernel_periodic (n : ℕ) : Function.Periodic (shiftKernel n) 1 := by
  intro x
  apply Complex.ofReal_injective
  simp_rw [shiftKernel_expand,Complex.ofReal_add,Complex.ofReal_one,wave_translate,wave_one,mul_one]

theorem shiftKernel_integral_center (n : ℕ) : (∫ y in (-1/2:ℝ)..1/2, shiftKernel n y)=1 := by
  rw [show (1/2:ℝ)=-1/2+1 by norm_num,shift_period_integral (shiftKernel_periodic n),shiftKernel_integral]

theorem shiftKernel_first_moment (n : ℕ) : (∫ y in (-1/2:ℝ)..1/2, shiftKernel n y*y)=0 := by
  have h := intervalIntegral.integral_comp_sub_left (a:=(-1/2:ℝ)) (b:=1/2) (fun y => shiftKernel n y*y) 0
  simp only [zero_sub] at h
  simp_rw [shiftKernel_even,mul_neg] at h
  rw [intervalIntegral.integral_neg] at h
  linarith only [h]

theorem shiftRamp_bound {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : ℝ) :
    |value (shiftRamp ε n) x| ≤ 1/2 := by
  unfold value
  rw [shiftRamp_eval_complex hε,Complex.ofReal_re]
  let f (y : ℝ) := shiftKernel n y*smoothSaw ε (x-y)
  have hF : Continuous f := (shiftKernel_continuous n).mul
    ((smoothSaw_smooth hε 0).continuous.comp (continuous_const.sub continuous_id))
  have hK : Continuous (fun y => (1/2:ℝ)*shiftKernel n y) := continuous_const.mul (shiftKernel_continuous n)
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1/2:ℝ) ≤ 1/2)).trans ?_
  apply (intervalIntegral.integral_mono_on (by norm_num) (hF.abs.intervalIntegrable _ _)
    (hK.intervalIntegrable _ _) (fun y _ => ?_)).trans_eq ?_
  · rw [intervalIntegral.integral_const_mul,shiftKernel_integral_center,mul_one]
  · unfold f
    rw [abs_mul,abs_of_nonneg (shiftKernel_nonneg n y),mul_comm]
    exact mul_le_mul_of_nonneg_right (smoothSaw_bound ε _) (shiftKernel_nonneg n y)

theorem shiftRamp_affine {ε x : ℝ} (hε : 0 < ε) (hx : Int.fract x ∈ Icc (2*ε) (1-2*ε))
    (n : ℕ) :
    |value (shiftRamp ε n) x-(Int.fract x-1/2)| ≤
      2*(2*n+1)*(Real.cos (Real.pi*ε))^(2*n) := by
  let k := shiftKernel n
  let A := Int.fract x-1/2
  let f (y : ℝ) := k y*(smoothSaw ε (x-y)-(A-y))
  let M := 2*(2*n+1:ℝ)*(Real.cos (Real.pi*ε))^(2*n)
  have hM : 0 ≤ M := by unfold M; rw [pow_mul]; positivity
  have hA : |A| ≤ 1/2 := abs_le.mpr ⟨by unfold A; linarith [Int.fract_nonneg x],
    by unfold A; linarith [Int.fract_lt_one x]⟩
  have hEq (y : ℝ) (hy : |y| ≤ ε) : smoothSaw ε (x-y)=A-y := by
    have hy' := abs_le.mp hy
    have hgood : Int.fract x-y ∈ Icc ε (1-ε) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hFr (z : ℝ) (hz : z ∈ Icc ε (1-ε)) : Int.fract z=z :=
      Int.fract_eq_self.mpr ⟨hε.le.trans hz.1,by linarith [hz.2]⟩
    have h' : Int.fract (x-y)=Int.fract x-y := by
      rw [← Int.fract_sub_intCast (x-y) ⌊x⌋,show x-y-(⌊x⌋:ℝ)=Int.fract x-y by unfold Int.fract; ring]
      exact hFr _ hgood
    rw [smoothSaw_exact hε (h'.symm ▸ hgood),h']
    unfold A
    ring
  have hb (y : ℝ) (hy : y ∈ uIoc (-1/2:ℝ) (1/2)) : ‖f y‖ ≤ M := by
    rw [uIoc_of_le (by norm_num)] at hy
    have hy' : |y| ≤ 1/2 := abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
    by_cases hyε : |y| ≤ ε
    · simp only [f,hEq y hyε,sub_self,mul_zero,norm_zero]
      exact hM
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (shiftKernel_nonneg n y)]
    have hD : |smoothSaw ε (x-y)-(A-y)| ≤ 2 := by
      linarith only [smoothSaw_bound ε (x-y),hA,hy',abs_sub (smoothSaw ε (x-y)) (A-y),abs_sub A y]
    exact (mul_le_mul (shiftKernel_tail hε hy' (le_of_lt (not_le.mp hyε)) n) hD (abs_nonneg _)
      (by rw [pow_mul]; positivity)).trans_eq (by unfold M; ring)
  have hB := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hF : Continuous (fun y => k y*smoothSaw ε (x-y)) := (shiftKernel_continuous n).mul
    ((smoothSaw_smooth hε 0).continuous.comp (continuous_const.sub continuous_id))
  have hkA : Continuous (fun y => k y*(A-y)) := (shiftKernel_continuous n).mul (continuous_const.sub continuous_id)
  have hInt : (∫ y in (-1/2:ℝ)..1/2, k y*(A-y))=A := by
    simp_rw [mul_sub, mul_comm (k _) A]
    rw [intervalIntegral.integral_sub (f:=fun y => A*k y) (g:=fun y => k y*y)
      ((continuous_const.mul (shiftKernel_continuous n)).intervalIntegrable _ _)
      (((shiftKernel_continuous n).mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,shiftKernel_integral_center,shiftKernel_first_moment,mul_one,sub_zero]
  unfold value
  rw [shiftRamp_eval_complex hε,Complex.ofReal_re]
  change |(∫ y in (-1/2:ℝ)..1/2, k y*smoothSaw ε (x-y))-A| ≤ M
  rw [← hInt]
  rw [← intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hkA.intervalIntegrable _ _)]
  unfold f at hB
  simp_rw [mul_sub] at hB ⊢
  simpa only [Real.norm_eq_abs,show (1/2:ℝ)-(-1/2)=1 by norm_num,abs_one,mul_one] using hB

end KAM.Supplement
