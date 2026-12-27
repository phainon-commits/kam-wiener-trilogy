import KAM.III.ProfileContinuity
import KAM.III.ProfileTaylor
import KAM.I.FourierSmooth

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile MeasureTheory
open scoped ComplexConjugate ContDiff

def varAddPhase (p q : Phase) : Phase where
  seq := p.seq + q.seq
  weighted := (p.weighted.add q.weighted).of_nonneg_of_le
    (fun j => mul_nonneg (KAM.I.Wiener.weight_pos _ j).le (norm_nonneg _))
    (fun j => by
      change KAM.I.Wiener.weight s j * ‖p.seq j + q.seq j‖ ≤
        KAM.I.Wiener.weight s j * ‖p.seq j‖ + KAM.I.Wiener.weight s j * ‖q.seq j‖
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (KAM.I.Wiener.weight_pos _ j).le)
  real := fun j => by
    change p.seq (-j) + q.seq (-j) = conj (p.seq j + q.seq j)
    rw [map_add, p.real, q.real]
  mean_zero := by
    change p.seq 0 + q.seq 0 = 0
    rw [p.mean_zero, q.mean_zero, add_zero]

theorem varAddPhase_val (p q : Phase) (x : ℝ) :
    (varAddPhase p q).val x = p.val x + q.val x := by
  unfold Phase.val
  change (eval (p.seq + q.seq) x).re = _
  rw [p.stripMem.eval_add q.stripMem (z:=x) (by simp), Complex.add_re]

theorem varPhaseExp_add (p q : Phase) (x : ℝ) :
    phaseExp (varAddPhase p q) x = phaseExp p x * phaseExp q x := by
  unfold phaseExp
  rw [varAddPhase_val, Complex.ofReal_add, add_mul, Complex.exp_add]

def varCosPhase (m : ℤ) (hm : m ≠ 0) (t : ℝ) : Phase where
  seq := spike m ((t / 2 : ℝ) : ℂ) + spike (-m) ((t / 2 : ℝ) : ℂ)
  weighted := by
    apply summable_of_ne_finset_zero (s := ({m, -m} : Finset ℤ))
    intro j hj
    have hj' : j ≠ m ∧ j ≠ -m := by simpa using hj
    simp [spike, hj'.1, hj'.2]
  real := fun j => by
    have he₁ : (-j = m) ↔ j = -m := by omega
    have he₂ : (-j = -m) ↔ j = m := by omega
    simp only [Pi.add_apply, spike, he₁, he₂, map_add]
    have hc : conj (((t/2 : ℝ):ℂ)) = ((t/2 : ℝ):ℂ) := Complex.conj_ofReal _
    split_ifs <;> simp only [hc,map_zero,add_comm]
  mean_zero := by
    have h₁ : (0 : ℤ) ≠ m := Ne.symm hm
    have h₂ : (0 : ℤ) ≠ -m := by omega
    simp [spike, h₁, h₂]

theorem varCosPhase_eval (m : ℤ) (hm : m ≠ 0) (t x : ℝ) :
    eval (varCosPhase m hm t).seq x =
      ((t / 2 : ℝ) : ℂ) * (wave m x + wave (-m) x) := by
  change eval (spike m ((t / 2 : ℝ) : ℂ) + spike (-m) ((t / 2 : ℝ) : ℂ)) x = _
  have h₁ : Mem 0 (spike m ((t / 2 : ℝ) : ℂ)) := summable_spike _ _ _
  have h₂ : Mem 0 (spike (-m) ((t / 2 : ℝ) : ℂ)) := summable_spike _ _ _
  rw [h₁.eval_add h₂ (z:=x) (by simp), eval_spike, eval_spike, mul_add]

theorem varCosPhase_val_bound (m : ℤ) (hm : m ≠ 0) (t x : ℝ) :
    |(varCosPhase m hm t).val x| ≤ |t| := by
  unfold Phase.val
  rw [varCosPhase_eval]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul_of_nonneg_left (norm_add_le (wave m (x:ℂ)) (wave (-m) (x:ℂ)))
    (show 0 ≤ |t| / 2 by positivity)
  simp only [wave_real] at h
  linarith

theorem varCosPhase_neg_val (m : ℤ) (hm : m ≠ 0) (t x : ℝ) :
    (varCosPhase m hm (-t)).val x = -(varCosPhase m hm t).val x := by
  unfold Phase.val
  rw [varCosPhase_eval, varCosPhase_eval, neg_div, Complex.ofReal_neg, neg_mul, Complex.neg_re]

def varCarrier (b : ℤ) (p : Phase) (x : ℝ) : ℂ := wave b x * phaseExp p x

theorem varCarrier_norm (b : ℤ) (p : Phase) (x : ℝ) : ‖varCarrier b p x‖ = 1 := by
  simp [varCarrier, wave_real, phaseExp_norm]

theorem varCarrier_continuous (b : ℤ) (p : Phase) : Continuous (varCarrier b p) :=
  (wave_continuous b).mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const))

theorem varCarrier_score (b : ℤ) (p : Phase) : weightedScore (varCarrier b p) = B b p :=
  (B_eq_weightedScore b p).symm

theorem varCoeff_wave (f : ℝ → ℂ) (j m : ℤ) :
    unitCoeff (fun x => f x * wave m x) j = unitCoeff f (j-m) := by
  unfold unitCoeff
  apply intervalIntegral.integral_congr
  intro x _
  change f x * wave m x * wave (-j) x = f x * wave (-(j-m)) x
  rw [show -(j-m) = m + -j by omega, wave_add]
  ring

theorem varCoeff_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (j : ℤ) :
    unitCoeff (fun x => f x + g x) j = unitCoeff f j + unitCoeff g j := by
  unfold unitCoeff
  simp only [add_mul]
  exact intervalIntegral.integral_add ((hf.mul (wave_continuous (-j))).intervalIntegrable _ _)
    ((hg.mul (wave_continuous (-j))).intervalIntegrable _ _)

theorem varCoeff_scale (f : ℝ → ℂ) (a : ℂ) (j : ℤ) :
    unitCoeff (fun x => a * f x) j = a * unitCoeff f j := by
  unfold unitCoeff
  simp only [mul_assoc, intervalIntegral.integral_const_mul]

theorem varCoeff_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (j : ℤ) :
    unitCoeff (fun x => f x - g x) j = unitCoeff f j - unitCoeff g j := by
  unfold unitCoeff
  simp only [sub_mul]
  exact intervalIntegral.integral_sub ((hf.mul (wave_continuous (-j))).intervalIntegrable _ _)
    ((hg.mul (wave_continuous (-j))).intervalIntegrable _ _)

theorem varScore_summable {f : ℝ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    Summable (fun j => w j * ‖unitCoeff f j‖) := by
  apply weight_summable.of_nonneg_of_le
    (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _))
  intro j
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (coeff_bound hf j) (weight_nonneg j)

theorem varScore_perturb {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf₁ : ∀ x, ‖f x‖ ≤ 1) (hg₁ : ∀ x, ‖g x‖ ≤ 1)
    {D : ℝ} (hd : ∀ x, ‖f x - g x‖ ≤ D) :
    weightedScore f ≤ weightedScore g + KAM.III.Profile.mass * D := by
  have hs (j : ℤ) : w j * ‖unitCoeff f j‖ ≤
      w j * ‖unitCoeff g j‖ + w j * D := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg j)
    have he := coeff_perturb hf hg D hd j
    calc
      ‖unitCoeff f j‖ =
          ‖(unitCoeff f j - unitCoeff g j) + unitCoeff g j‖ := by rw [sub_add_cancel]
      _ ≤ ‖unitCoeff g j‖ + D := (norm_add_le _ _).trans (by linarith)
  unfold weightedScore KAM.III.Profile.mass
  have h := (varScore_summable hf₁).tsum_le_tsum hs
    ((varScore_summable hg₁).add (weight_summable.mul_right D))
  rwa [Summable.tsum_add (varScore_summable hg₁) (weight_summable.mul_right D), tsum_mul_right] at h

end KAM.Supplement
