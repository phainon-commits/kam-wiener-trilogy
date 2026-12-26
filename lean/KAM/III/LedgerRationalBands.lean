import KAM.III.LedgerRationalLambda
import KAM.III.LedgerRationalCenter

noncomputable section
namespace KAM.III

theorem rational_band_exponent_lower {P U T a w σ γ D q : ℝ}
    (hP : 1 < P) (hU : 0 < U) (hU' : P^(0.5:ℝ) ≤ 2*U)
    (hT : T=P^(0.5-a+w)) (ha : a ≤ 0.01458)
    (hq : 0 < q) (hq' : q ≤ 2*P^γ)
    (hD : 1/(8*q^2) ≤ D)
    (hσ : (U*T/P)*D ≤ 2*P^σ)
    (hLarge : 128 ≤ P^(0.00001:ℝ)) :
    -(0.01459:ℝ)+w-2*γ ≤ σ := by
  have hp := zero_lt_one.trans hP
  have ht : 0 < T := by rw [hT]; positivity
  have hFactor : P^(-a+w)/2 ≤ U*T/P := by
    have h := mul_le_mul_of_nonneg_right hU' (show 0 ≤ T/P by positivity)
    have he : P^(0.5:ℝ)*(T/P)=P^(-a+w) := by
      rw [hT,← mul_div_assoc,← Real.rpow_add hp]
      have H := Real.rpow_sub hp (0.5+(0.5-a+w)) 1
      rw [Real.rpow_one P] at H
      rw [← H,show (0.5:ℝ)+(0.5-a+w)-1 = -a+w by ring]
    rw [he] at h
    linarith only [h,show 2*U*(T/P)=2*(U*T/P) by ring]
  have hInv : 1/(32*P^(2*γ)) ≤ 1/(8*q^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have H := pow_le_pow_left₀ hq.le hq' 2
    rw [mul_pow,← Real.rpow_two (P^γ),← Real.rpow_mul hp.le] at H
    rw [show (2:ℝ)*γ=γ*2 by ring]
    nlinarith only [H]
  have h₀ : P^(-a+w-2*γ)/64 ≤ (U*T/P)*D := by
    refine (show P^(-a+w-2*γ)/64 = (P^(-a+w)/2)*(1/(32*P^(2*γ))) by
      rw [Real.rpow_sub hp]
      ring).le.trans (mul_le_mul hFactor (hInv.trans hD) (by positivity) (by positivity))
  have h₁ : P^(-a+w-2*γ) ≤ 128*P^σ := by linarith only [h₀.trans hσ]
  have h₂ : P^(-a+w-2*γ) ≤ P^(0.00001+σ) := by
    rw [Real.rpow_add hp]
    exact h₁.trans (mul_le_mul_of_nonneg_right hLarge (by positivity))
  have hh := (Real.rpow_le_rpow_left_iff hP).1 h₂
  linarith

theorem rational_band_exponent_floor {w γ σ : ℝ}
    (hw : w ≤ 0.00958) (hγ : γ ≤ w+0.00015)
    (hσ : -(0.01459:ℝ)+w-2*γ ≤ σ) : -(0.02447:ℝ) ≤ σ := by linarith

theorem rational_dyadic_scale {P t : ℝ} (hP : 1 < P) (ht : 0 < t) :
    let k := ⌊Real.log t/Real.log 2⌋
    let e := ((k:ℝ)*Real.log 2)/Real.log P
    P^e ≤ t ∧ t < 2*P^e := by
  dsimp only
  let k := ⌊Real.log t/Real.log 2⌋
  let e := ((k:ℝ)*Real.log 2)/Real.log P
  have hL := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hPLog := Real.log_pos hP
  have h₁ := (le_div_iff₀ hL).1 (Int.floor_le (Real.log t/Real.log 2))
  have h₂ := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (Real.log t/Real.log 2))
  have he : Real.log (P^e)=(k:ℝ)*Real.log 2 := by
    dsimp [e]
    rw [Real.log_rpow (zero_lt_one.trans hP),div_mul_cancel₀ _ hPLog.ne']
  have hPe : 0 < P^e := by positivity
  constructor
  · apply (Real.log_le_log_iff hPe ht).1
    rw [he]
    exact h₁
  · apply (Real.log_lt_log_iff ht (mul_pos (by norm_num) hPe)).1
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hPe.ne',he]
    linarith

theorem rational_band_allowance_exponent (z : Ledger.Point) :
    z.countExp=0.1205+max 0 (z.sExp+0.01458-z.wExp+2*z.gExp) := by
  unfold Ledger.Point.countExp Ledger.Point.v₁ Ledger.Point.sExp Ledger.Point.wExp Ledger.Point.gExp
  by_cases h : (0:ℝ) ≤ z.s/100000+0.01458-z.w/100000+2*(z.g/100000)
  · rw [max_eq_right h]
    have h₀ : 12050 ≤ 12050+z.s+1458-z.w+2*z.g := by linarith
    rw [max_eq_right h₀]
    ring
  · rw [max_eq_left (le_of_not_ge h)]
    have h₀ : 12050+z.s+1458-z.w+2*z.g ≤ 12050 := by linarith
    rw [max_eq_left h₀]
    norm_num

end KAM.III