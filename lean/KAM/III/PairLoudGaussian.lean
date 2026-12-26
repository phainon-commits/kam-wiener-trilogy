import KAM.III.PairLoudRows
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.I.Strip KAM.II.Packet MeasureTheory

def gaussianPhase (R : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-(1-(Real.pi*R:ℝ)*Complex.I)*(x:ℂ)^2)

theorem gaussianPhase_factor (R x : ℝ) :
    gaussianPhase R x = (Real.exp (-x^2):ℂ)*waveR (R*x^2/2) := by
  unfold gaussianPhase waveR wave mode
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem gaussianPhase_integrable (R : ℝ) : Integrable (gaussianPhase R) := by
  apply integrable_cexp_neg_mul_sq
  simp [Complex.mul_re]

theorem gaussianPhase_sq (R : ℝ) :
    ‖∫ x, gaussianPhase R x‖^2 = Real.pi / ‖1-(Real.pi*R:ℝ)*Complex.I‖ := by
  have h := integral_gaussian_sq_complex
    (b:=1-(Real.pi*R:ℝ)*Complex.I) (by simp [Complex.mul_re])
  have he := congrArg norm h
  simpa only [gaussianPhase,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] using he

theorem gaussianPhase_lower {R : ℝ} (hR : 1 ≤ R) :
    (1/2:ℝ)/Real.sqrt R ≤ ‖∫ x, gaussianPhase R x‖ := by
  have hR₀ := zero_lt_one.trans_le hR
  have hπ := Real.pi_pos
  have hπ' : (1:ℝ) ≤ Real.pi := by linarith only [Real.one_le_pi_div_two]
  let Z : ℂ := 1-(Real.pi*R:ℝ)*Complex.I
  have hZ : 0 < ‖Z‖ := by
    apply norm_pos_iff.mpr
    intro h
    have H := congrArg Complex.re h
    simp [Z,Complex.mul_re] at H
  have hZ' : ‖Z‖ ≤ 2*Real.pi*R := calc
    _ ≤ ‖(1:ℂ)‖+‖(Real.pi*R:ℝ)*Complex.I‖ := norm_sub_le _ _
    _ = 1+Real.pi*R := by
      rw [norm_mul,Complex.norm_I,mul_one,norm_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (mul_pos hπ hR₀)]
    _ ≤ _ := by nlinarith only [mul_le_mul hπ' hR (by positivity) hπ.le]
  have hG : 1/(2*R) ≤ ‖∫ x, gaussianPhase R x‖^2 := by
    rw [gaussianPhase_sq]
    change 1/(2*R) ≤ Real.pi/‖Z‖
    exact (div_le_div_iff₀ (by positivity) hZ).mpr (by linarith only [hZ'])
  have h₁ : ((1/2:ℝ)/Real.sqrt R)^2=1/(4*R) := by
    rw [div_pow,Real.sq_sqrt hR₀.le]
    ring
  have h₂ : (1:ℝ)/(4*R) ≤ 1/(2*R) := by
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hR₀])
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)).mp
    (h₁.le.trans (h₂.trans hG))

end KAM.III.History.LoudPhase
