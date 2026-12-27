import KAM.Supplement.ShiftKernel
import KAM.III.ProfileTaylor

/-! A square-root bound for the normalizing factor of the cosine-power kernel. -/
noncomputable section
namespace KAM.Supplement

open KAM.III.Profile MeasureTheory Set

private theorem bernoulli_sub (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (m : ℕ) :
    1-(m:ℝ)*z ≤ (1-z)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hz')
    have he := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hz) hz
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [h,he]

/-- The factor in front of the cosine power grows at most as the square root of the degree. -/
theorem shiftKernel_total_sqrt_bound {n : ℕ} (hn : 0 < n) :
    (2:ℝ)^(2*n)/((2*n).choose n:ℝ) ≤ 16*Real.sqrt n := by
  let s := Real.sqrt (n:ℝ)
  let d : ℝ := 1/(8*s)
  let z : ℝ := 1/(8*(n:ℝ))
  let c : ℝ := (2:ℝ)^(2*n)/((2*n).choose n:ℝ)
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hs : 0 < s := Real.sqrt_pos.mpr hn₀
  have hs' : 1 ≤ s := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn₁
  have hss : s^2 = (n:ℝ) := Real.sq_sqrt hn₀.le
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hs'])
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hn₁])
  have hcz (x : ℝ) (hx : x ∈ Icc 0 d) : 1-z ≤ Real.cos (Real.pi*x) := by
    have hπ : Real.pi*x ≤ 4*d :=
      (mul_le_mul_of_nonneg_right Real.pi_lt_four.le hx.1).trans
        (mul_le_mul_of_nonneg_left hx.2 (by norm_num))
    have hsq := pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hx.1) hπ 2
    have he : (4*d)^2/2 = z := by
      dsimp only [d,z]
      field_simp [hs.ne',hn₀.ne']
      nlinarith only [hss]
    linarith only [cos_quadratic (Real.pi*x),hsq,he]
  have hb : 3/4 ≤ (1-z)^(2*n) := by
    have hh := bernoulli_sub z hz hz' (2*n)
    have hzEq : (n:ℝ)*z = 1/8 := by
      dsimp [z]
      field_simp [hn₀.ne']
    push_cast at hh
    linarith only [hh,hzEq]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hx (x : ℝ) (hx : x ∈ Icc 0 d) : 3/4*c ≤ shiftKernel n x := by
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr hz') (hcz x hx) (2*n)
    unfold shiftKernel
    rw [mul_pow, mul_div_right_comm]
    change 3/4*c ≤ c*(Real.cos (Real.pi*x))^(2*n)
    calc
      _ ≤ (Real.cos (Real.pi*x))^(2*n)*c := mul_le_mul_of_nonneg_right (hb.trans hh) hc
      _ = _ := mul_comm _ _
  have hint := intervalIntegral.integral_mono_on (μ:=volume) hd intervalIntegrable_const
    ((shiftKernel_continuous n).intervalIntegrable 0 d) hx
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hint
  have hsplit : (∫ x in (0:ℝ)..d, shiftKernel n x) + (∫ x in d..(1:ℝ), shiftKernel n x) =
      ∫ x in (0:ℝ)..(1:ℝ), shiftKernel n x :=
    intervalIntegral.integral_add_adjacent_intervals
      ((shiftKernel_continuous n).intervalIntegrable 0 d)
      ((shiftKernel_continuous n).intervalIntegrable d 1)
  rw [shiftKernel_integral] at hsplit
  have hright : 0 ≤ ∫ x in d..(1:ℝ), shiftKernel n x :=
    intervalIntegral.integral_nonneg hd' (fun x _ => shiftKernel_nonneg n x)
  have hm : d*(3/4*c) ≤ 1 := by linarith only [hint,hsplit,hright]
  have hdiv : (3/4*c)/(8*s) ≤ 1 := by
    simpa only [d,one_div,inv_mul_eq_div] using hm
  have h := (div_le_iff₀ (by positivity : 0 < 8*s)).1 hdiv
  change c ≤ 16*s
  linarith only [h,hs]

end KAM.Supplement
