import KAM.III.ProfileVariationLinear

/-! Sharp loss of the score when a single Fourier pair is reduced. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set
open scoped ComplexConjugate

theorem shrinkPair_lower_score (p : Phase) (b : ℤ) {j : ℤ} (hj : p.seq j ≠ 0)
    (hB : W ≤ B b p) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    B b p - (offPeakL2*(Real.sqrt 2*‖p.seq j‖))*t -
      (mass*(Real.sqrt 2*‖p.seq j‖)^2/2)*t^2 ≤ B b (shrinkPair p j t ht ht') := by
  let q := shrinkPair p j t ht ht'
  let v := (pairPhase p j).val
  let F := fun x : ℝ => wave b x*phaseExp p x
  let G := fun x : ℝ => wave b x*phaseExp q x
  let J := alignedCoefficients F
  let H := fun x : ℝ => eval J x
  let z := B b p
  let D := Real.sqrt 2*‖p.seq j‖
  have hj₀ : j ≠ 0 := by intro h; exact hj (h ▸ p.mean_zero)
  have hD : 0 < D := mul_pos (Real.sqrt_pos.2 (by norm_num)) (norm_pos_iff.mpr hj)
  have hv : Continuous v := (pairPhase p j).continuous
  have hc (u : Phase) : Continuous (fun x : ℝ => wave b x*phaseExp u x) :=
    (wave_continuous b).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp u.continuous).mul continuous_const))
  have hunit (u : Phase) (x : ℝ) : ‖wave b x*phaseExp u x‖ = 1 := by
    rw [norm_mul,wave_real,phaseExp_norm,one_mul]
  have hf : Continuous F := hc p
  have hg : Continuous G := hc q
  have hf₁ : ∀ x, ‖F x‖ = 1 := hunit p
  have hg₁ : ∀ x, ‖G x‖ = 1 := hunit q
  have hJ (k : ℤ) : ‖J k‖ = w k := alignedCoefficients_norm F k
  have hJm := dual_mem (fun k => (hJ k).le)
  have hH : Continuous H := hJm.continuous_eval le_rfl
  have hHb (x : ℝ) : ‖H x‖ ≤ mass := by
    refine (hJm.eval_bound (z:=x) (by simp)).trans_eq ?_
    rw [← l1_eq_size]
    exact tsum_congr hJ
  have hFz : weightedScore F = z := (B_eq_weightedScore b p).symm
  have hpair := alignedCoefficients_pair F hf.measurable
    (Filter.Eventually.of_forall (fun x => (hf₁ x).le))
  rw [hFz] at hpair
  have hz : (∫ x in (0:ℝ)..1, (F x*conj (H x)).re) = z := by
    have hi : IntervalIntegrable (fun x => F x*conj (H x)) volume 0 1 :=
      (hf.mul hH.star).intervalIntegrable _ _
    exact (Complex.reCLM.intervalIntegral_comp_comm hi).trans (congrArg Complex.re hpair)
  have hres := aligned_residual_energy F hf hf₁ (hFz.symm ▸ hB)
  rw [hFz] at hres
  let e := fun x : ℝ => ‖H x-(z:ℂ)*F x‖
  have he : Continuous e := (hH.sub (continuous_const.mul hf)).norm
  have hv₂ : (∫ x in (0:ℝ)..1, v x^2) = D^2 := by
    dsimp only [v,D]
    rw [pair_l2_eq hj₀,mul_pow,Real.sq_sqrt (by norm_num)]
  have hev := integral_product_of_square_bounds he hv.abs offPeakL2_pos hD
    (show (∫ x in (0:ℝ)..1, e x^2) ≤ _ from hres)
    (by simpa only [sq_abs] using hv₂.le)
  have hphase (x : ℝ) : G x = F x*Complex.exp (((-t*v x:ℝ):ℂ)*Complex.I) := by
    unfold G F phaseExp
    rw [show q.val x = p.val x-t*v x from shrinkPair_value p j ht ht']
    push_cast
    rw [show ((p.val x:ℂ)-(t:ℂ)*(v x:ℂ))*Complex.I =
       (p.val x:ℂ)*Complex.I+(-(t:ℂ)*(v x:ℂ))*Complex.I by ring,Complex.exp_add]
    ring
  have hpoint (x : ℝ) :
      (F x*conj (H x)).re-t*(e x*|v x|)-(mass*t^2/2)*v x^2 ≤ (G x*conj (H x)).re := by
    rw [hphase]
    have h := real_first_variation (z:=H x) (hf₁ x) z t (v x) ht
    refine le_trans ?_ h
    have hM := mul_le_mul_of_nonneg_right (hHb x) (show 0 ≤ v x^2*t^2/2 by positivity)
    change _ ≤ (F x*conj (H x)).re-t*(e x*|v x|)-‖H x‖*v x^2*t^2/2
    nlinarith only [hM]
  have h₁ : IntervalIntegrable (fun x => (F x*conj (H x)).re) volume 0 1 := (Complex.continuous_re.comp (hf.mul hH.star)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x => t*(e x*|v x|)) volume 0 1 := ((he.mul hv.abs).const_mul t).intervalIntegrable _ _
  have h₃ : IntervalIntegrable (fun x => (mass*t^2/2)*v x^2) volume 0 1 := ((hv.pow 2).const_mul (mass*t^2/2)).intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun x => (G x*conj (H x)).re) volume 0 1 := (Complex.continuous_re.comp (hg.mul hH.star)).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono_on zero_le_one ((h₁.sub h₂).sub h₃) h₄
    (fun x _ => hpoint x)
  rw [intervalIntegral.integral_sub (h₁.sub h₂) h₃,intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hz,hv₂] at hi
  have hu := pair_le_score (fun k => (hJ k).le) hg.measurable
    (Filter.Eventually.of_forall (fun x => (hg₁ x).le))
  have hgH : IntervalIntegrable (fun x => G x*conj (H x)) volume 0 1 := (hg.mul hH.star).intervalIntegrable _ _
  have heq := Complex.reCLM.intervalIntegral_comp_comm hgH
  rw [show weightedScore G = B b q from (B_eq_weightedScore b q).symm] at hu
  have hu' : (∫ x in (0:ℝ)..1, (G x * conj (H x)).re) ≤ B b q := by
    exact heq.le.trans hu
  have hlinear := mul_le_mul_of_nonneg_left hev ht
  change z-(offPeakL2*D)*t-(mass*D^2/2)*t^2 ≤ B b q
  nlinarith only [hi,hu',hlinear]

end KAM.III.Profile
