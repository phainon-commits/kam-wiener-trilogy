import KAM.I.StripConvolution
import KAM.I.StripLoss

/-! Evaluation and multiplication of Fourier series on closed strips. -/
noncomputable section
namespace KAM.I.Strip

def wave (k : ℤ) (z : ℂ) := Complex.exp (mode k * z)

def eval (f : Seq) (z : ℂ) := ∑' k, f k * wave k z

theorem mode_add (i j : ℤ) : mode (i+j) = mode i + mode j := by
  simp only [mode, Int.cast_add, mul_add, Complex.ofReal_add, add_mul]

theorem wave_add (i j : ℤ) (z : ℂ) : wave (i+j) z = wave i z * wave j z := by
  simp only [wave, mode_add, add_mul, Complex.exp_add]

theorem wave_translate (i : ℤ) (x y : ℂ) : wave i (x+y) = wave i x * wave i y := by
  simp only [wave, mul_add, Complex.exp_add]

theorem wave_norm {z : ℂ} {ρ : ℝ} (hz : |z.im| ≤ ρ) (k : ℤ) :
    ‖wave k z‖ ≤ weight ρ k := by
  rw [wave, Complex.norm_exp, weight, Real.exp_le_exp]
  simp only [mode, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero,
    zero_sub, add_zero]
  have h : -(k:ℝ) * z.im ≤ |(k:ℝ)| * ρ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)
  linarith

variable {ρ : ℝ} {f g : Seq} {z : ℂ}

theorem term_bound (f : Seq) (hz : |z.im| ≤ ρ) (k : ℤ) :
    ‖f k * wave k z‖ ≤ mass ρ f k := by
  rw [norm_mul, mul_comm, mass]
  exact mul_le_mul_of_nonneg_right (wave_norm hz _) (norm_nonneg _)

theorem Mem.terms (hf : Mem ρ f) (hz : |z.im| ≤ ρ) :
    Summable fun k => ‖f k * wave k z‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound f hz) hf.summable

theorem Mem.eval_bound (hf : Mem ρ f) (hz : |z.im| ≤ ρ) :
    ‖eval f z‖ ≤ size ρ f :=
  (norm_tsum_le_tsum_norm (hf.terms hz)).trans
    ((hf.terms hz).tsum_le_tsum (term_bound f hz) hf.summable)

theorem Mem.product (hf : Mem ρ f) (hg : Mem ρ g) (hρ : 0 ≤ ρ) :
    Mem ρ (conv f g) ∧ size ρ (conv f g) ≤ size ρ f * size ρ g :=
  (weighted_conv (weight_pos ρ) (weight_add hρ) hf.summable hg.summable).2

theorem Mem.eval_conv (hf : Mem ρ f) (hg : Mem ρ g) (hz : |z.im| ≤ ρ) :
    eval (conv f g) z = eval f z * eval g z := by
  let t := fun p : ℤ × ℤ => f p.1 * wave p.1 z * (g p.2 * wave p.2 z)
  have ht : Summable t := summable_mul_of_summable_norm
    (f := fun k => f k * wave k z) (g := fun k => g k * wave k z) (hf.terms hz) (hg.terms hz)
  have hq : Summable (fun p => t (pairs p)) := pairs.summable_iff.mpr ht
  calc
    _ = ∑' p, t (pairs p) := by
      rw [hq.tsum_prod]
      apply tsum_congr
      intro k
      rw [conv, ← tsum_mul_right]
      apply tsum_congr
      intro j
      change f j * g (k-j) * wave k z =
        f j * wave j z * (g (k-j) * wave (k-j) z)
      rw [mul_mul_mul_comm (f j), ← wave_add, add_sub_cancel]
    _ = ∑' p, t p := pairs.tsum_eq _
    _ = _ := (tsum_mul_tsum_of_summable_norm
    (f := fun k => f k * wave k z) (g := fun k => g k * wave k z) (hf.terms hz) (hg.terms hz)).symm

end KAM.I.Strip
