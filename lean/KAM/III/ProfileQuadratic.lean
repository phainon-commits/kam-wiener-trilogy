import KAM.III.ProfileBelow
import KAM.III.ProfileSmall

/-! Quadratic Fourier approximation for first-harmonic phases. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory

theorem exp_quadratic_error {t : ℝ} (ht : |t| ≤ 1) :
    ‖Complex.exp ((t:ℂ)*Complex.I) - (1+(t:ℂ)*Complex.I-((t^2/2:ℝ):ℂ))‖ ≤ |t|^3/4 := by
  let q := Complex.exp ((t:ℂ)*Complex.I) - (1+(t:ℂ)*Complex.I-((t^2/2:ℝ):ℂ))
  have hR : q.re = Real.cos t-(1-t^2/2) := by
    simp [q,Complex.exp_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_im,Complex.mul_re,pow_two]
  have hI : q.im = Real.sin t-t := by
    simp [q,Complex.exp_mul_I,Complex.cos_ofReal_im,Complex.sin_ofReal_re,Complex.mul_im,pow_two]
  have he : ‖q‖ ≤ |q.re|+|q.im| := by
    calc
      _ = ‖(q.re:ℂ)+(q.im:ℂ)*Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ |q.re|+|q.im| := by
        simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using
          norm_add_le (q.re:ℂ) ((q.im:ℂ)*Complex.I)
  have hC : |q.re| ≤ |t|^4/24 := by
    rw [hR,abs_of_nonneg (sub_nonneg.mpr (cos_quadratic t)),pow_abs,abs_of_nonneg (by positivity)]
    linarith only [cos_quartic t]
  have hS : |q.im| ≤ |t|^3/6 := hI ▸ sin_cubic t
  have hP : |t|^4 ≤ |t|^3 := by
    rw [pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (show 0 ≤ |t|^3 by positivity)
  linarith only [he,hC,hS,hP,show 0 ≤ |t|^3 by positivity]

def quadraticApprox (p : Phase) (x : ℝ) : ℂ :=
  1+(p.val x:ℂ)*Complex.I-((p.val x^2/2:ℝ):ℂ)

theorem quadraticApprox_coeff (p : Phase) {z : ℝ} (h : p.cost ≤ z) (hz : z ≤ 1) (j : ℤ) :
    ‖unitCoeff (phaseExp p) j - unitCoeff (quadraticApprox p) j‖ ≤ z^3/4 := by
  have hG : Continuous (phaseExp p) := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  have hQ : Continuous (quadraticApprox p) := by
    unfold quadraticApprox
    exact (continuous_const.add ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)).sub
      (Complex.continuous_ofReal.comp ((p.continuous.pow 2).div_const 2))
  apply coeff_perturb hG hQ (z^3/4) _ j
  intro x
  have hx := (p.val_bound x).trans h
  exact (exp_quadratic_error (hx.trans hz)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 3) (by norm_num))

end KAM.III.Profile

