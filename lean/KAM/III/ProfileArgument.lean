import KAM.III.ProfileNormalize

/-! The real argument coefficients inherit the logarithm's quadratic decay. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip
open scoped ComplexConjugate

def imagSeq (f : Seq) : Seq :=
  ((2:ℂ)*Complex.I)⁻¹ • (f - reflect f)

theorem reflect_mem {f : Seq} (hf : Mem 0 f) : Mem 0 (reflect f) := by
  unfold Mem KAM.I.Strip.mass
  simpa [reflect,weight,Function.comp_def] using
    (Equiv.neg ℤ).summable_iff.mpr (hf.abs_summable le_rfl)

theorem imagSeq_mem {f : Seq} (hf : Mem 0 f) : Mem 0 (imagSeq f) :=
  ((hf.sub (reflect_mem hf)).1.scale _).1

theorem imagSeq_eval {f : Seq} (hf : Mem 0 f) (x : ℝ) :
    eval (imagSeq f) x = ((eval f x).im:ℂ) := by
  rw [imagSeq,eval_scale,hf.eval_sub (reflect_mem hf) (z:=x) (by simp),eval_reflect,
    Complex.im_eq_sub_conj,div_eq_mul_inv,mul_comm]

theorem imagSeq_real {f : Seq} (hf : Mem 0 f) : RealSeq (imagSeq f) :=
  (imagSeq_mem hf).real_of_eval le_rfl fun x => by simp [imagSeq_eval hf x]

theorem imagSeq_decay {f : Seq} {C : ℝ} (_hC : 0 ≤ C)
    (hf : ∀ j : ℤ, |(j:ℝ)|^2*‖f j‖ ≤ C) (j : ℤ) :
    |(j:ℝ)|^2*‖imagSeq f j‖ ≤ C := by
  have hneg := hf (-j)
  rw [Int.cast_neg,abs_neg] at hneg
  simp only [imagSeq,reflect,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_I,
    mul_one]
  have he : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [he]
  have ht := mul_le_mul_of_nonneg_left (norm_sub_le (f j) (conj (f (-j))))
    (show 0 ≤ |(j:ℝ)|^2*(2:ℝ)⁻¹ by positivity)
  rw [Complex.norm_conj] at ht
  nlinarith only [ht,hf j,hneg]

end KAM.III.Profile
