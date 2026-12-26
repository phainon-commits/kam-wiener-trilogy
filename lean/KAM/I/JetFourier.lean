import KAM.I.StripOrthogonal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fourier recovery, conjugation and means on the real axis. -/
noncomputable section
namespace KAM.I.Strip
open scoped ComplexConjugate
open MeasureTheory

variable {ρ : ℝ} {f g : Seq}

theorem Mem.continuous_eval (hf : Mem ρ f) (hp : 0 ≤ ρ) :
    Continuous (fun x : ℝ => eval f x) :=
  continuous_tsum (f := fun k (x : ℝ) => f k * wave k x)
    (fun i => continuous_const.mul (wave_continuous i))
    (hf.abs_summable hp) (fun n x => by rw [norm_mul,wave_real,mul_one])

theorem Mem.fourier (hf : Mem ρ f) (hp : 0 ≤ ρ) (j : ℤ) :
    (∫ x in (0:ℝ)..1, eval f x * conj (wave j x)) = f j := by
  let F := fun (i : ℤ) (x : ℝ) => f i * (wave i x * conj (wave j x))
  have hc (i) : Continuous (F i) :=
    continuous_const.mul ((wave_continuous i).mul (wave_continuous j).star)
  have hs : HasSum (fun i => ∫ x in (0:ℝ)..1, F i x)
      (∫ x in (0:ℝ)..1, eval f x * conj (wave j x)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun i _ => ‖f i‖) (fun i => (hc i).aestronglyMeasurable)
    · intro i
      exact .of_forall fun x _ => by simp [F,wave_real]
    · exact .of_forall fun _ _ => hf.abs_summable hp
    · exact intervalIntegrable_const
    · refine .of_forall ?_
      intro x _
      have h := (hf.terms (z := x) (by simpa using hp)).of_norm.hasSum.mul_right
        (conj (wave j x))
      simpa only [F,eval,mul_assoc] using h
  rw [← hs.tsum_eq]
  rw [tsum_eq_single j]
  · simp [F,intervalIntegral.integral_const_mul,wave_ortho]
  · intro i hi
    simp [F,intervalIntegral.integral_const_mul,wave_ortho,hi]

theorem Mem.eval_ext {σ : ℝ} (hf : Mem ρ f) (hg : Mem σ g) (hp : 0 ≤ ρ) (hq : 0 ≤ σ)
    (he : ∀ x : ℝ, eval f x = eval g x) : f = g := by
  funext k
  rw [← hf.fourier hp k,← hg.fourier hq k]
  simp_rw [he]

theorem Mem.integral_eval (hf : Mem ρ f) (hp : 0 ≤ ρ) :
    (∫ x in (0:ℝ)..1, eval f x) = f 0 := by simpa using hf.fourier hp 0

def reflect (f : Seq) (i : ℤ) : ℂ := conj (f (-i))

def RealSeq (f : Seq) : Prop := ∀ i, f (-i) = conj (f i)

theorem eval_reflect_complex (f : Seq) (x : ℂ) :
    eval (reflect f) (conj x) = conj (eval f x) := by
  unfold eval
  rw [Complex.conj_tsum,← (Equiv.neg ℤ).tsum_eq (fun i => conj (f i * wave i x))]
  apply tsum_congr
  intro i
  have hc : conj (wave (-i) x) = wave i (conj x) := by
    simp only [wave, ← Complex.exp_conj, map_mul, map_neg, mode, Complex.conj_ofReal,
      Complex.conj_I, Int.cast_neg, mul_neg, Complex.ofReal_neg, neg_mul,neg_neg]
  change reflect f i * wave i (conj x) = conj (f (-i) * wave (-i) x)
  rw [map_mul,hc]
  rfl

theorem eval_reflect (f : Seq) (x : ℝ) : eval (reflect f) x = conj (eval f x) := by
  simpa only [Complex.conj_ofReal] using eval_reflect_complex f x

theorem RealSeq.eval_real (hf : RealSeq f) (x : ℝ) : ((eval f x).re : ℂ) = eval f x := by
  have h : reflect f = f := by funext i; simp [reflect,hf i]
  have he := eval_reflect f x
  rw [h] at he
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp he.symm
  rw [hr,Complex.ofReal_re]

theorem Mem.real_of_eval (hf : Mem ρ f) (hp : 0 ≤ ρ)
    (he : ∀ x : ℝ, ((eval f x).re : ℂ) = eval f x) : RealSeq f := by
  have hm : Mem 0 (reflect f) := by
    unfold Mem mass
    simpa [reflect,Function.comp_def] using (Equiv.neg ℤ).summable_iff.mpr (hf.abs_summable hp)
  have href := hm.eval_ext hf le_rfl hp fun x => by
    rw [eval_reflect]
    exact Complex.conj_eq_iff_real.mpr ⟨_,(he x).symm⟩
  intro i
  simpa [reflect] using (congrFun href (-i)).symm

end KAM.I.Strip
