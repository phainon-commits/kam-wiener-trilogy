import KAM.Supplement.ShiftPullback

/-! The finite positive cosine kernel for the logarithmic ramp approximation. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet KAM.III KAM.III.Profile
open Finset MeasureTheory Set Filter
open scoped ComplexConjugate Topology

def shiftKernel (n : ℕ) (x : ℝ) : ℝ := (2*Real.cos (Real.pi*x))^(2*n)/((2*n).choose n:ℝ)

def shiftKernelWeight (n : ℕ) (j : ℤ) : ℝ :=
  if -(n:ℤ) ≤ j ∧ j ≤ n then ((2*n).choose (j+n).toNat:ℝ)/((2*n).choose n:ℝ) else 0

theorem shift_choose_pos (n : ℕ) : 0 < ((2*n).choose n:ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

theorem shiftKernel_nonneg (n : ℕ) (x : ℝ) : 0 ≤ shiftKernel n x := by
  unfold shiftKernel
  rw [pow_mul]
  exact div_nonneg (pow_nonneg (sq_nonneg _) _) (shift_choose_pos n).le

theorem shiftKernel_even (n : ℕ) (x : ℝ) : shiftKernel n (-x)=shiftKernel n x := by
  simp only [shiftKernel,mul_neg,Real.cos_neg]

theorem shiftKernelWeight_right (n : ℕ) (j : ℤ) : 0 ≤ shiftKernelWeight n j ∧ shiftKernelWeight n j ≤ 1 := by
  unfold shiftKernelWeight
  split
  · refine ⟨by positivity, (div_le_one₀ (shift_choose_pos n)).mpr ?_⟩
    have h := Nat.choose_le_middle (j+n).toNat (2*n)
    have he : 2*n/2=n := by omega
    rw [he] at h
    exact_mod_cast h
  · exact ⟨le_rfl,zero_le_one⟩

theorem shiftKernelWeight_zero (n : ℕ) : shiftKernelWeight n 0=1 := by
  unfold shiftKernelWeight
  rw [if_pos (by omega),zero_add,Int.toNat_natCast,div_self (shift_choose_pos n).ne']

theorem shiftKernelWeight_support {n : ℕ} {j : ℤ} (hj : n < j.natAbs) :
    shiftKernelWeight n j=0 := by
  rw [shiftKernelWeight,if_neg]
  omega

theorem shift_wave_power (j : ℤ) (n : ℕ) (z : ℂ) : wave j z^n=wave ((n:ℤ)*j) z := by
  rw [wave,wave,← Complex.exp_nat_mul]
  congr 1
  unfold mode
  push_cast
  ring

theorem shiftKernel_cosine (x : ℝ) : (↑(2*Real.cos (Real.pi*x)):ℂ) = waveR (x/2)+waveR (-(x/2)) := by
  rw [Complex.ofReal_mul,Complex.ofReal_cos]
  unfold Complex.cos waveR wave mode
  push_cast
  rw [show ((2:ℂ)*(Real.pi:ℂ)*(1:ℂ)*Complex.I)*((x:ℂ)/2)=(Real.pi:ℂ)*(x:ℂ)*Complex.I by ring]
  rw [show ((2:ℂ)*(Real.pi:ℂ)*(1:ℂ)*Complex.I)*(-((x:ℂ)/2))=-((Real.pi:ℂ)*(x:ℂ))*Complex.I by ring]
  ring

theorem shiftKernel_poly (n : ℕ) (x : ℝ) :
    (shiftKernel n x:ℂ) = ∑ j ∈ range (2*n+1),
      (↑((2*n).choose j):ℂ)/(↑((2*n).choose n):ℂ)*wave ((j:ℤ)-n) x := by
  unfold shiftKernel
  rw [Complex.ofReal_div,Complex.ofReal_pow,shiftKernel_cosine,add_pow]
  simp only [Complex.ofReal_natCast]
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ 2*n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  have hWave : waveR (x/2)^j*waveR (-(x/2))^(2*n-j)=wave ((j:ℤ)-n) x := by
    unfold waveR
    rw [shift_wave_power,shift_wave_power,← waveR_cast_mul,← waveR_cast_mul,← waveR_add]
    simp only [Int.cast_natCast,mul_one,Nat.cast_sub hj',Nat.cast_mul,Nat.cast_ofNat]
    rw [← waveR_cast_mul]
    congr 1
    push_cast
    ring
  rw [hWave,div_eq_mul_inv]
  ring

theorem shiftKernel_expand (n : ℕ) (x : ℝ) :
    (shiftKernel n x:ℂ)=∑ j ∈ Wiener.indices n, (shiftKernelWeight n j:ℂ)*wave j x := by
  let e (j : ℕ) : ℤ := (j:ℤ)-n
  have he : (range (2*n+1)).image e=Wiener.indices n := by
    ext k
    rw [Wiener.mem_indices,Finset.mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have hj' := mem_range.mp hj
      unfold e
      omega
    · intro hk
      refine ⟨(k+(n:ℤ)).toNat,mem_range.mpr (by omega),?_⟩
      unfold e
      omega
  rw [shiftKernel_poly,← he,sum_image (by intro a _ b _ hab; unfold e at hab; omega)]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hrow : shiftKernelWeight n (e j)=((2*n).choose j:ℝ)/((2*n).choose n:ℝ) := by
    unfold shiftKernelWeight e
    rw [if_pos (by omega),sub_add_cancel,Int.toNat_natCast]
  rw [hrow,Complex.ofReal_div]
  push_cast
  rfl

theorem shiftKernel_continuous (n : ℕ) : Continuous (shiftKernel n) := by
  unfold shiftKernel
  fun_prop

theorem shiftKernel_integral (n : ℕ) : (∫ x in (0:ℝ)..1, shiftKernel n x)=1 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [shiftKernel_expand]
  rw [intervalIntegral.integral_finsetSum (f:=fun j x => (shiftKernelWeight n j:ℂ)*wave j x)
    (fun i _ => (continuous_const.mul (wave_continuous i)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,integral_wave]
  have h0 : (0:ℤ) ∈ Wiener.indices n := by simp
  rw [Finset.sum_eq_single_of_mem 0 h0 (fun i _ hi => by simp only [if_neg hi,mul_zero]),
    if_pos rfl,shiftKernelWeight_zero,Complex.ofReal_one,one_mul]

theorem shiftKernel_total_bound (n : ℕ) : (2:ℝ)^(2*n)/((2*n).choose n:ℝ) ≤ 2*n+1 := by
  apply (div_le_iff₀ (shift_choose_pos n)).mpr
  have h : (2:ℕ)^(2*n) ≤ (2*n+1)*((2*n).choose n) := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ j ∈ range (2*n+1), ((2*n).choose n) := sum_le_sum fun j _ => by
        have he : 2*n/2=n := by omega
        simpa only [he] using Nat.choose_le_middle j (2*n)
      _ = _ := by simp
  exact_mod_cast h

theorem shiftKernel_tail {ε y : ℝ} (hε : 0 < ε) (hy : |y| ≤ 1/2)
    (hy' : ε ≤ |y|) (n : ℕ) : shiftKernel n y ≤ (2*n+1:ℝ)*(Real.cos (Real.pi*ε))^(2*n) := by
  have hb : Real.pi*|y| ≤ Real.pi/2 := by nlinarith only [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  have hby : 0 ≤ Real.cos (Real.pi*|y|) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (abs_nonneg y)],hb⟩
  have hM := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ Real.pi*ε by positivity)
    (show Real.pi*|y| ≤ Real.pi by linarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hy' Real.pi_pos.le)
  have he : Real.cos (Real.pi*|y|)=Real.cos (Real.pi*y) := by
    rw [show Real.pi*|y|=|Real.pi*y| by rw [abs_mul,abs_of_pos Real.pi_pos],Real.cos_abs]
  rw [he] at hby hM
  unfold shiftKernel
  rw [mul_pow,mul_div_right_comm]
  exact mul_le_mul (shiftKernel_total_bound n) (pow_le_pow_left₀ hby hM _) (pow_nonneg hby _)
    (by positivity)

end KAM.Supplement
