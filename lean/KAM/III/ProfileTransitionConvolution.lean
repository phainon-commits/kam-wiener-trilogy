import KAM.I.JetInverse
import KAM.III.ProfileTransitionFourierMass
import KAM.I.StripExponential

/-! Exact Fourier convolution for a phase observed on an integer progression. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

private theorem phaseExp_eval_exp (p : Phase) (x : ℝ) :
    eval (expSeq (Complex.I • p.seq)) x = phaseExp p x := by
  have ha := (p.stripMem.scale Complex.I).1
  rw [ha.eval_exp (by simp),phaseExp,eval_scale]
  have hr := p.real.eval_conj (x:ℂ)
  rw [Complex.conj_ofReal] at hr
  obtain ⟨y,hy⟩ := Complex.conj_eq_iff_real.mp hr.symm
  rw [Phase.val,hy,Complex.ofReal_re,mul_comm]

private theorem phaseExp_coeff_exp (p : Phase) :
    expSeq (Complex.I • p.seq) = unitCoeff (phaseExp p) := by
  have he := ((p.stripMem.scale Complex.I).1.exp_bound le_rfl).1
  funext j
  have hj := he.fourier le_rfl j
  simpa only [phaseExp_eval_exp,wave_conjugate,unitCoeff] using hj.symm

theorem phaseExp_fourier_mem (p : Phase) : Mem 0 (unitCoeff (phaseExp p)) := by
  rw [← phaseExp_coeff_exp]
  exact ((p.stripMem.scale Complex.I).1.exp_bound le_rfl).1

theorem phaseExp_fourier_eval (p : Phase) (x : ℝ) :
    eval (unitCoeff (phaseExp p)) x = phaseExp p x := by
  rw [← phaseExp_coeff_exp,phaseExp_eval_exp]

theorem profile_progression_convolution (p : Phase) (f : ℝ → ℂ)
    (hf : Continuous f) (hmag : ∀ x, ‖f x‖ ≤ 1) (P l : ℤ) :
    unitCoeff (fun x => phaseExp p ((P:ℝ)*x)*f x) l =
      ∑' n : ℤ, unitCoeff (phaseExp p) n * unitCoeff f (l-n*P) := by
  let a := unitCoeff (phaseExp p)
  let G := fun (n : ℤ) (x : ℝ) => a n * (f x*wave (n*P-l) x)
  have ha := (phaseExp_fourier_mem p).abs_summable le_rfl
  have hc (n : ℤ) : Continuous (G n) :=
    continuous_const.mul (hf.mul (wave_continuous _))
  have hn (n : ℤ) (x : ℝ) : ‖G n x‖ ≤ ‖a n‖ := by
    simp only [G,norm_mul,wave_real,mul_one]
    simpa using mul_le_mul_of_nonneg_left (hmag x) (norm_nonneg (a n))
  have hw (n : ℤ) (x : ℝ) : wave (n*P-l) x = wave n (((P:ℝ)*x:ℝ):ℂ)*wave (-l) x := by
    rw [sub_eq_add_neg,wave_add]
    congr 1
    unfold wave mode
    push_cast
    congr 1
    ring
  have hs (x : ℝ) :
      HasSum (fun n => G n x) (phaseExp p ((P:ℝ)*x)*f x*wave (-l) x) := by
    have ht := ((phaseExp_fourier_mem p).terms (z:=((P:ℝ)*x:ℝ)) (by simp)).of_norm.hasSum
    change HasSum (fun n => a n * wave n (((P:ℝ)*x:ℝ):ℂ)) (eval a ((P:ℝ)*x:ℝ)) at ht
    rw [phaseExp_fourier_eval] at ht
    have he (n : ℤ) : G n x = (a n * wave n (((P:ℝ)*x:ℝ):ℂ))*f x*wave (-l) x := by
      dsimp only [G]
      rw [hw]
      ring
    simp_rw [he]
    exact (ht.mul_right (f x)).mul_right (wave (-l) x)
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a:=(0:ℝ)) (b:=1) (μ:=volume) (F:=G) (fun n _ => ‖a n‖)
    (fun n => (hc n).measurable.aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun x _ => hn n x))
    (Filter.Eventually.of_forall (fun _ _ => ha))
    intervalIntegrable_const (Filter.Eventually.of_forall (fun x _ => hs x))
  have he (n : ℤ) : (∫ x in (0:ℝ)..1, G n x) = a n*unitCoeff f (l-n*P) := by
    rw [unitCoeff,← intervalIntegral.integral_const_mul]
    simp [G,neg_sub]
  exact (by simpa only [he,unitCoeff,a] using hi.tsum_eq.symm)

end KAM.III.Profile
