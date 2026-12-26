import KAM.III.ProfileMultiplierFourier

/-! Weighted Fourier energy as the absolutely convergent pair sum. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

theorem multiplier_integral_wave (n : ℤ) :
    (∫ x in (0:ℝ)..1, (multiplier x:ℂ)*wave n x) = (p n.natAbs:ℂ) := by
  have h := multiplierSeq_mem.fourier le_rfl (-n)
  simp only [multiplier_seq_eval,wave_conjugate,neg_neg,multiplierSeq,Int.natAbs_neg] at h
  exact h

def weightedEnergy (u : Seq) : ℝ := ∫ x in (0:ℝ)..1, multiplier x*‖eval u x‖^2

theorem weighted_pair_sum {u : Seq} (hu : ∀ j, ‖u j‖ ≤ w j) :
    HasSum (fun v : ℤ × ℤ => (p (v.1-v.2).natAbs:ℝ)*(u v.1*conj (u v.2)).re)
      (weightedEnergy u) := by
  let G := fun (v : ℤ × ℤ) (x : ℝ) =>
    (u v.1*conj (u v.2))*((multiplier x:ℂ)*wave (v.1-v.2) x)
  have hc (v : ℤ × ℤ) : Continuous (G v) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp multiplier_continuous).mul (wave_continuous _))
  have hm (x : ℝ) : ‖(multiplier x:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (multiplier_positive x).le]
    have hh := (abs_le.mp (multiplier_bound x)).2
    rw [multiplier_deviation] at hh
    linarith
  have hnorm (v : ℤ × ℤ) (x : ℝ) : ‖G v x‖ ≤ 2*(w v.1*w v.2) := by
    simp only [G,norm_mul,Complex.norm_conj,wave_real,mul_one]
    exact (mul_le_mul (mul_le_mul (hu _) (hu _) (norm_nonneg _) (weight_nonneg _))
      (hm x) (norm_nonneg _) (mul_nonneg (weight_nonneg _) (weight_nonneg _))).trans_eq (mul_comm _ _)
  have hpoint (x : ℝ) :
      HasSum (fun v => G v x) ((multiplier x:ℂ)*(‖eval u x‖^2:ℝ)) := by
    let a := fun j : ℤ => u j*wave j x
    let b := fun k : ℤ => conj (u k*wave k x)
    have ha := (dual_mem hu).terms (z:=x) (by simp)
    have hb : Summable (fun k => ‖b k‖) := by simpa [b] using ha
    have hs : Summable (fun v : ℤ × ℤ => a v.1*b v.2) := summable_mul_of_summable_norm ha hb
    have hprod := tsum_mul_tsum_of_summable_norm (f:=a) (g:=b) ha hb
    have hb' : (∑' k, b k) = conj (eval u x) :=
      ((RCLike.hasSum_conj' ℂ).mpr ha.of_norm.hasSum).tsum_eq
    change eval u x*(∑' k, b k) = _ at hprod
    rw [hb',Complex.mul_conj,Complex.normSq_eq_norm_sq] at hprod
    have hg (v : ℤ × ℤ) : G v x = (multiplier x:ℂ)*(a v.1*b v.2) := by
      unfold G a b
      rw [map_mul,wave_conjugate,sub_eq_add_neg,wave_add]
      ring
    simp_rw [hg]
    rw [hprod]
    exact hs.hasSum.mul_left _
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence (a:=(0:ℝ)) (b:=1)
    (μ:=volume) (F:=G) (fun v _ => 2*(w v.1*w v.2))
    (fun v => (hc v).measurable.aestronglyMeasurable)
    (fun v => Filter.Eventually.of_forall (fun x _ => hnorm v x))
    (Filter.Eventually.of_forall (fun _ _ =>
      (weight_summable.mul_of_nonneg weight_summable weight_nonneg weight_nonneg).mul_left 2))
    intervalIntegrable_const (Filter.Eventually.of_forall (fun x _ => hpoint x))
  have hin (v : ℤ × ℤ) : (∫ x in (0:ℝ)..1, G v x) =
      (u v.1*conj (u v.2))*(p (v.1-v.2).natAbs:ℂ) := by
    dsimp [G]
    rw [intervalIntegral.integral_const_mul,multiplier_integral_wave]
  simp_rw [hin] at hi
  have h := Complex.reCLM.hasSum hi
  have hh : (∫ x in (0:ℝ)..1, ((multiplier x*‖eval u x‖^2:ℝ):ℂ)) =
      (weightedEnergy u:ℂ) := by
    exact Complex.ofRealCLM.intervalIntegral_comp_comm
      ((multiplier_continuous.mul (((dual_mem hu).continuous_eval le_rfl).norm.pow 2)).intervalIntegrable
        (μ:=volume) 0 1)
  simp only [Complex.reCLM_apply,← Complex.ofReal_mul] at h
  rw [hh,Complex.ofReal_re] at h
  simpa [Complex.mul_re,← Complex.ofReal_ratCast,mul_comm] using h

end KAM.III.Profile.Certificate
