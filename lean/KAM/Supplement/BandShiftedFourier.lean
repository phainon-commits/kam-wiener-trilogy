import KAM.Supplement.BandLatticeMix
import KAM.II.ColumnTransport
import KAM.II.LagSeries

/-! Fourier coefficients on either horizontal line of a strip. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open scoped ComplexConjugate

theorem band_line_mem {f : Strip.Seq} {y : ℝ} (hf : Mem |y| f) : Mem 0 (line f y) := by
  refine (hf.bound (C := 1) fun i => ?_).1
  rw [mass,weight_real,one_mul,line_norm,one_mul,mass,weight]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hπ : 0 ≤ 2*Real.pi := by positivity
  have h := mul_le_mul_of_nonneg_left (neg_le_abs ((i:ℝ)*y)) hπ
  rw [abs_mul] at h
  nlinarith only [h]

theorem band_line_eval (f : Strip.Seq) (x y : ℝ) :
    eval (line f y) x = eval f ((x:ℂ)+(y:ℂ)*Complex.I) := by
  unfold eval
  apply tsum_congr
  intro j
  rw [line,wave_translate]
  ring

theorem band_shifted_fourier {f : Strip.Seq} {y : ℝ} (hf : Mem |y| f) (i : ℤ) :
    line f y i = ∫ x in (0:ℝ)..1, eval f ((x:ℂ)+(y:ℂ)*Complex.I)*wave (-i) x := by
  simpa only [band_line_eval,wave_neg_conj_lag] using ((band_line_mem hf).fourier le_rfl i).symm

theorem band_shifted_coefficient {f : Strip.Seq} {y E : ℝ} (hf : Mem |y| f) (i : ℤ)
    (h : ‖∫ x in (0:ℝ)..1, eval f ((x:ℂ)+(y:ℂ)*Complex.I)*wave (-i) x‖ ≤ E) :
    ‖f i‖ ≤ E*Real.exp (2*Real.pi*i*y) := by
  rw [← band_shifted_fourier hf, line_norm] at h
  have hF := mul_le_mul_of_nonneg_right h (Real.exp_pos (2*Real.pi*i*y)).le
  rwa [mul_right_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hF

end KAM.Supplement
