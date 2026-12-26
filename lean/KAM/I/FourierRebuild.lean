import KAM.I.FourierSmooth
import Mathlib.Analysis.Fourier.AddCircle

/-! The period-one Fourier inversion theorem in the strip normalization. -/
noncomputable section
namespace KAM.I.Smooth
open Strip
open scoped ContDiff

theorem fourier_wave (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (1:ℝ)) = wave n x := by
  rw [fourier_coe_apply,wave,mode]
  congr 1
  push_cast
  ring

theorem rebuild {g : ℝ → ℂ} (hg : Continuous g) (hp : Function.Periodic g 1)
    (hm : Mem 0 (coeff g)) (x : ℝ) : eval (coeff g) x = g x := by
  let G : C(AddCircle (1:ℝ),ℂ) := ⟨hp.lift,by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr
    exact hg⟩
  have hG (y : ℝ) : G (y : AddCircle (1:ℝ)) = g y := hp.lift_coe y
  have hC : fourierCoeff G = coeff g := by
    funext k
    rw [fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add,div_one,one_smul,smul_eq_mul,fourier_wave,hG,coeff]
  have hS : Summable (fourierCoeff G) := hC.symm ▸ (hm.abs_summable le_rfl).of_norm
  have hx := has_pointwise_sum_fourier_series_of_summable hS (x : AddCircle (1:ℝ))
  simp only [hC,fourier_wave,hG,smul_eq_mul] at hx
  exact hx.tsum_eq

theorem real_modes {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (hz : ∫ x in (0:ℝ)..1, f x = 0) :
    ∃ a : Strip.Seq, RealSeq a ∧ a 0 = 0 ∧ (∀ n : ℕ, Wiener.Mem (Wiener.weight (n:ℝ)) a) ∧
      ∀ x : ℝ, eval a x = (f x:ℂ) := by
  let g := fun x => (f x:ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
  have hper : Function.Periodic g 1 := fun x => congrArg Complex.ofReal (hp x)
  have hzero : coeff g 0 = 0 := by simp [coeff,g,intervalIntegral.integral_ofReal,hz]
  have hm := moments hg hper hzero
  have h₀ : Mem 0 (coeff g) := by
    unfold Mem mass
    simpa [Wiener.Mem,Wiener.weight] using hm 0
  have he := rebuild hg.continuous hper h₀
  refine ⟨coeff g,h₀.real_of_eval le_rfl ?_,hzero,hm,he⟩
  intro x
  rw [he]
  rfl

end KAM.I.Smooth
