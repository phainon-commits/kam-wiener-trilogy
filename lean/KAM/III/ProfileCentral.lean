import KAM.III.ProfileTaylor
import KAM.III.ProfileOnset

/-! Quantitative transfer from the pointwise Taylor bounds to the Fourier rows. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set

def phaseSquare (p : Phase) : ℝ := ∫ x in (0:ℝ)..1, (p.val x)^2

theorem phaseSquare_nonneg (p : Phase) : 0 ≤ phaseSquare p :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)

theorem phase_mean (p : Phase) : (∫ x in (0:ℝ)..1, p.val x) = 0 := by
  unfold Phase.val
  change (∫ x in (0:ℝ)..1, Complex.reCLM (eval p.seq x)) = 0
  rw [Complex.reCLM.intervalIntegral_comp_comm (p.stripMem.continuous_eval le_rfl |>.intervalIntegrable _ _),
    p.stripMem.integral_eval le_rfl,p.mean_zero]
  rfl

theorem coeff_half (p : Phase) (j : ℤ) :
    ‖unitCoeff (phaseExp p) j - ((if j=0 then 1 else 0)+p.seq j*Complex.I)‖ ≤ phaseSquare p/2 := by
  rw [← coeff_linear_phase p]
  let g := phaseExp p
  let f : ℝ → ℂ := fun x => 1+(p.val x:ℂ)*Complex.I
  let F := fun x => g x*wave (-j) x-f x*wave (-j) x
  have hg : Continuous g := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  have hf : Continuous f := continuous_const.add
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  have hF : Continuous F := (hg.mul (wave_continuous _)).sub (hf.mul (wave_continuous _))
  have hE (x : ℝ) : ‖F x‖ ≤ (p.val x)^2/2 := by
    unfold F
    rw [← sub_mul,norm_mul,wave_real,mul_one]
    change ‖Complex.exp ((p.val x:ℂ)*Complex.I)-(1+(p.val x:ℂ)*Complex.I)‖ ≤ _
    rw [← sub_sub]
    exact exp_linear_half _
  change ‖unitCoeff g j-unitCoeff f j‖ ≤ _
  unfold unitCoeff
  rw [← intervalIntegral.integral_sub
    (f:=fun x => g x*wave (-j) x) (g:=fun x => f x*wave (-j) x)
    ((hg.mul (wave_continuous _)).intervalIntegrable _ _)
    ((hf.mul (wave_continuous _)).intervalIntegrable _ _)]
  exact (intervalIntegral.norm_integral_le_integral_norm (f:=F) zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one (hF.norm.intervalIntegrable _ _)
      ((p.continuous.pow 2 |>.div_const _).intervalIntegrable _ _) (fun x _ => hE x)).trans_eq
      (by rw [intervalIntegral.integral_div,phaseSquare]; rfl))

theorem norm_le_re_abs_im {z : ℂ} (h : 0 ≤ z.re) : ‖z‖ ≤ z.re+|z.im| := by
  calc
    _ = ‖(z.re:ℂ)+(z.im:ℂ)*Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ _ := by
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h] using
        norm_add_le ((z.re:ℂ)) ((z.im:ℂ)*Complex.I)

theorem coeff_zero_small (p : Phase) (hp : p.cost ≤ 1/2) :
    ‖unitCoeff (phaseExp p) 0‖ ≤ 1-(13/32)*phaseSquare p := by
  let q := unitCoeff (phaseExp p) 0
  have hsize (x : ℝ) : |p.val x| ≤ 1/2 := (p.val_bound x).trans hp
  have hcos (x : ℝ) : Real.cos (p.val x) ≤ 1-(47/96)*(p.val x)^2 := by
    have hq := pow_le_pow_left₀ (abs_nonneg _) (hsize x) 2
    rw [sq_abs] at hq
    have hh := mul_le_mul_of_nonneg_right hq (sq_nonneg (p.val x))
    nlinarith only [hh,cos_quartic (p.val x)]
  have hsin (x : ℝ) : |Real.sin (p.val x)-p.val x| ≤ (p.val x)^2/12 := by
    have h := sin_cubic (p.val x)
    have hh := mul_le_mul_of_nonneg_right (hsize x) (sq_nonneg |p.val x|)
    rw [sq_abs] at hh
    rw [pow_succ,sq_abs,mul_comm] at h
    linarith only [h,hh]
  have hg : Continuous (phaseExp p) := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  have hq (L : ℂ →L[ℝ] ℝ) : L q = ∫ x in (0:ℝ)..1, L (phaseExp p x) := by
    unfold q unitCoeff
    simp only [neg_zero,wave_zero_mode,mul_one]
    exact (L.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)).symm
  have hre (x : ℝ) : (phaseExp p x).re = Real.cos (p.val x) := by
    simp [phaseExp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have him (x : ℝ) : (phaseExp p x).im = Real.sin (p.val x) := by
    simp [phaseExp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have hqr : q.re = ∫ x in (0:ℝ)..1, Real.cos (p.val x) := by
    rw [show q.re = Complex.reCLM q from rfl,hq Complex.reCLM]
    simp only [Complex.reCLM_apply,hre]
  have hqi : q.im = ∫ x in (0:ℝ)..1, Real.sin (p.val x) := by
    rw [show q.im = Complex.imCLM q from rfl,hq Complex.imCLM]
    simp only [Complex.imCLM_apply,him]
  have hnon : 0 ≤ q.re := by
    rw [hqr]
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x _
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hsize x) 2
    rw [sq_abs] at hh
    nlinarith only [hh,cos_quadratic (p.val x)]
  have hR : q.re ≤ 1-(47/96)*phaseSquare p := by
    rw [hqr]
    calc
      _ ≤ ∫ x in (0:ℝ)..1, 1-(47/96)*(p.val x)^2 :=
        intervalIntegral.integral_mono_on zero_le_one
          ((Real.continuous_cos.comp p.continuous).intervalIntegrable _ _)
          ((continuous_const.sub (continuous_const.mul (p.continuous.pow 2))).intervalIntegrable _ _)
          (fun x _ => hcos x)
      _ = _ := by
        rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun x => (47/96)*(p.val x)^2)
          (continuous_const.intervalIntegrable _ _) ((continuous_const.mul (p.continuous.pow 2)).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,phaseSquare]
        simp
  have hI : |q.im| ≤ phaseSquare p/12 := by
    have hmean : (∫ x in (0:ℝ)..1, Real.sin (p.val x)-p.val x) =
        ∫ x in (0:ℝ)..1, Real.sin (p.val x) := by
      rw [intervalIntegral.integral_sub (f:=fun x => Real.sin (p.val x)) (g:=p.val)
        ((Real.continuous_sin.comp p.continuous).intervalIntegrable _ _) (p.continuous.intervalIntegrable _ _),
        phase_mean,sub_zero]
    rw [hqi,← hmean]
    exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one
        (((Real.continuous_sin.comp p.continuous).sub p.continuous).abs.intervalIntegrable _ _)
        (((p.continuous.pow 2).div_const _).intervalIntegrable _ _) (fun x _ => hsin x)).trans_eq
          (by rw [intervalIntegral.integral_div,phaseSquare]; rfl))
  exact ((norm_le_re_abs_im hnon).trans (add_le_add hR hI)).trans_eq (by ring)

end KAM.III.Profile
