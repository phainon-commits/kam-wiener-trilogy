import KAM.III.ProfileNormalize
import KAM.III.ProfileFinite

/-! Loss of the dual pairing under projection of an aligned real argument. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set
open scoped ComplexConjugate

theorem pair_le_score {u : Seq} {f : ℝ → ℂ} (hu : ∀ j, ‖u j‖ ≤ w j)
    (hf : Measurable f) (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    (∫ x in (0:ℝ)..1, f x*conj (eval u x)).re ≤ weightedScore f := by
  have h := (pair_tsum hu hf hb).tsum_eq
  have hdom (j : ℤ) : ‖conj (u j)*unitCoeff f j‖ ≤ w j*‖unitCoeff f j‖ := by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hu j) (norm_nonneg _)
  have hs : Summable (fun j => w j*‖unitCoeff f j‖) := by
    have he (j : ℤ) : w j*‖unitCoeff f j‖ ≤ w j := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (coeff_bound_ae hb j) (weight_nonneg j)
    exact weight_summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)) he
  have ht := hs.of_nonneg_of_le (fun j => norm_nonneg _) hdom
  rw [← h]
  exact (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hdom hs))

theorem unit_multiplier_score (p : Phase) (b : ℤ) {c : ℂ} (hc : ‖c‖ = 1) :
    weightedScore (fun x => c*(wave b x*phaseExp p x)) = B b p := by
  rw [B_eq_weightedScore]
  unfold weightedScore
  apply tsum_congr
  intro j
  have h (x : ℝ) : (c*(wave b x*phaseExp p x))*wave (-j) x =
      c*((wave b x*phaseExp p x)*wave (-j) x) := by ring
  simp only [unitCoeff,h,intervalIntegral.integral_const_mul,norm_mul,hc,one_mul]

theorem re_exp_quadratic (t : ℝ) :
    1-t^2/2 ≤ (Complex.exp ((t:ℂ)*Complex.I)).re := by
  let z := Complex.exp ((t:ℂ)*Complex.I)
  have h1 : ‖z‖ = 1 := by simp [z,Complex.norm_exp]
  have h2 := radians_lipschitz t 0
  have h3 : ‖z-1‖^2 ≤ t^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) h2 2
    simpa [z,sq_abs] using h
  have h4 : ‖z-1‖^2 = 2-2*z.re := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,sub_zero]
    have hs : z.re*z.re+z.im*z.im=1 := by
      rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h1]
      norm_num
    nlinarith only [hs]
  change 1-t^2/2 ≤ z.re
  linarith only [h3,h4]

theorem projection_payoff {u f : Seq} (hu : ∀ j, ‖u j‖ = w j)
    (hf : Mem 0 f) (hr : RealSeq f)
    {η : ℂ} (hη : ‖η‖ = 1)
    (halign : ∀ x : ℝ,
      (η*wave 1 x*Complex.exp (((eval f x).re:ℂ)*Complex.I))*conj (eval u x) = (‖eval u x‖:ℂ))
    {D : ℕ} (hD : 0 < D) {A : ℝ} (hA : 0 ≤ A) (hdec : ∀ j : ℤ, |(j:ℝ)|^2*‖f j‖ ≤ A) :
    dualVal u-mass*A^2*((D:ℝ)^3)⁻¹ ≤ B 1 (projectPhase D f hr) := by
  let p := projectPhase D f hr
  let c := η*Complex.exp (((f 0).re:ℂ)*Complex.I)
  let ψ := fun x : ℝ => (eval (tailSeq D f) x).re
  let G := fun x : ℝ => c*(wave 1 x*phaseExp p x)
  have hc : ‖c‖ = 1 := by simp [c,hη,Complex.norm_exp]
  have hGc : Continuous G := continuous_const.mul ((wave_continuous 1).mul
     (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)))
  have hG (x : ℝ) : ‖G x‖ = 1 := by simp [G,hc,wave_real,phaseExp_norm]
  have hpair := pair_le_score (fun j => (hu j).le) hGc.measurable
    (Filter.Eventually.of_forall (fun x => (hG x).le))
  rw [show weightedScore G = B 1 p from unit_multiplier_score p 1 hc] at hpair
  have hmain (x : ℝ) :
      G x * conj (eval u x) = (‖eval u x‖:ℂ)*Complex.exp ((-ψ x:ℝ)*Complex.I) := by
    have hf0 : (eval f x).re = p.val x + ψ x + (f 0).re := by
      have h := congrArg Complex.re (eval_split_at_mean hf hr D x)
      simpa only [Complex.add_re,Complex.ofReal_re] using h
    have hphase : η*wave 1 x*Complex.exp (((eval f x).re:ℂ)*Complex.I) =
        G x * Complex.exp ((ψ x:ℝ)*Complex.I) := by
      rw [hf0]
      unfold G c phaseExp
      push_cast
      simp only [add_mul,Complex.exp_add]
      ring
    have hh := halign x
    rw [hphase] at hh
    have hi : (G x * conj (eval u x)) * Complex.exp ((ψ x:ℝ)*Complex.I) = (‖eval u x‖:ℂ) := by
      convert hh using 1
      ring
    calc
      _ = ((G x*conj (eval u x))*Complex.exp ((ψ x:ℝ)*Complex.I))*
            Complex.exp ((-ψ x:ℝ)*Complex.I) := by
        rw [mul_assoc (G x * conj (eval u x)),← Complex.exp_add]
        simp
      _ = _ := by rw [hi]
  have hu' := dual_mem (fun j => (hu j).le)
  have hUc := hu'.continuous_eval le_rfl
  have hnorm (x : ℝ) : ‖eval u x‖ ≤ mass := by
    exact (hu'.eval_bound (z:=x) (by simp)).trans_eq
      (by simp [size,KAM.I.Strip.mass,weight,hu,mass])
  have hpoint (x : ℝ) :
      ‖eval u x‖ - (mass/2)*‖eval (tailSeq D f) x‖^2 ≤
        (G x*conj (eval u x)).re := by
    rw [hmain,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hcos := mul_le_mul_of_nonneg_left (re_exp_quadratic (-ψ x)) (norm_nonneg (eval u x))
    have hh : |ψ x| ≤ ‖eval (tailSeq D f) x‖ := Complex.abs_re_le_norm _
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hsq
    have hErr := mul_le_mul (hnorm x) hsq (sq_nonneg _) mass_nonneg
    nlinarith only [hcos,hErr,neg_sq (ψ x)]
  have htc := (tail_mem hf D).continuous_eval le_rfl
  have hI := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=1) zero_le_one
    ((hUc.norm.sub (continuous_const.mul (htc.norm.pow 2))).intervalIntegrable _ _)
    ((Complex.continuous_re.comp (hGc.mul hUc.star)).intervalIntegrable _ _) (fun x _ => hpoint x)
  change (∫ x in (0:ℝ)..1, ‖eval u x‖ - (mass/2)*‖eval (tailSeq D f) x‖^2) ≤
    ∫ x in (0:ℝ)..1, (G x*conj (eval u x)).re at hI
  rw [intervalIntegral.integral_sub (f:=fun x => ‖eval u x‖)
    (g:=fun x => (mass/2)*‖eval (tailSeq D f) x‖^2)
    (hUc.norm.intervalIntegrable _ _)
    ((continuous_const.mul (htc.norm.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hI
  have hp' := (Complex.reCLM.intervalIntegral_comp_comm
    ((hGc.mul hUc.star).intervalIntegrable (μ:=volume) (0:ℝ) 1)).le
  have hmass := mul_le_mul_of_nonneg_left (projection_tail_energy hf hD hA hdec)
    (div_nonneg mass_nonneg (by norm_num : (0:ℝ) ≤ 2))
  have hm : dualVal u-mass*A^2*((D:ℝ)^3)⁻¹ ≤
      (∫ x in (0:ℝ)..1, ‖eval u x‖) - mass/2*(∫ x in (0:ℝ)..1, ‖eval (tailSeq D f) x‖^2) := by
    unfold dualVal
    nlinarith only [hmass]
  exact ((hm.trans hI).trans hp').trans hpair

end KAM.III.Profile
