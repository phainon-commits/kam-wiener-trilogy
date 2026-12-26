import KAM.III.ProfilePowers
import KAM.III.ProfileVariationPair
import KAM.III.ProfileTransitionConvolution

/-! Phase alignment and the residual that controls the first variation. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set
open scoped ComplexConjugate

def alignedCoefficients (f : ℝ → ℂ) (j : ℤ) : ℂ := (w j:ℂ)*polar (unitCoeff f j)

theorem alignedCoefficients_norm (f : ℝ → ℂ) (j : ℤ) :
    ‖alignedCoefficients f j‖ = w j := by
  rw [alignedCoefficients,norm_mul,polar_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg _)]

theorem alignedCoefficients_pair (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    (∫ x in (0:ℝ)..1, f x * conj (eval (alignedCoefficients f) x)) =
      (weightedScore f:ℂ) := by
  have h := (pair_tsum
    (fun j => (alignedCoefficients_norm f j).le) hf hb).tsum_eq
  have he (j : ℤ) :
      conj (alignedCoefficients f j)*unitCoeff f j =
      ((w j*‖unitCoeff f j‖:ℝ):ℂ) := by
    unfold alignedCoefficients
    rw [map_mul,Complex.conj_ofReal,mul_assoc,mul_comm (conj (polar _)),mul_polar_conj,
      Complex.ofReal_mul]
  simp_rw [he] at h
  simp_rw [← Complex.ofReal_tsum] at h
  exact h.symm

theorem aligned_weighted_energy (f : ℝ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖eval (alignedCoefficients f) x‖^2) = ∑' j, (w j)^2 := by
  let u := alignedCoefficients f
  have hu := dual_mem (fun j => (alignedCoefficients_norm f j).le)
  let G := fun x : ℝ => eval u x
  have hc : Continuous G := hu.continuous_eval le_rfl
  have hG (x : ℝ) : ‖G x‖ ≤ mass := by
    refine (hu.eval_bound (z:=x) (by simp)).trans_eq ?_
    rw [← l1_eq_size]
    exact tsum_congr (alignedCoefficients_norm f)
  let : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hL : MemLp G 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
    MemLp.of_bound hc.aestronglyMeasurable mass (Filter.Eventually.of_forall hG)
  have he := (hasSum_sq_fourierCoeffOn zero_lt_one hL).tsum_eq
  have hfcoeff (j : ℤ) : fourierCoeffOn (a:=0) (b:=1) zero_lt_one G j = u j := by
    rw [← coeff_as_Fourier]
    have hj := hu.fourier le_rfl j
    simpa only [wave_conjugate,unitCoeff,G] using hj
  simp_rw [hfcoeff,show ∀ j, ‖u j‖ = w j from alignedCoefficients_norm f] at he
  simpa using he.symm

def offPeakL2 : ℝ := Real.sqrt (∑' j, if j = 1 then 0 else (w j)^2)

theorem aligned_residual_energy (f : ℝ → ℂ) (hf : Continuous f)
    (hmag : ∀ x, ‖f x‖ = 1) (hG : W ≤ weightedScore f) :
    (∫ x in (0:ℝ)..1,
      ‖eval (alignedCoefficients f) x - (weightedScore f:ℂ)*f x‖^2) ≤ offPeakL2^2 := by
  let H : ℝ → ℂ := fun x => eval (alignedCoefficients f) x
  let G := weightedScore f
  have hH : Continuous H := (dual_mem (fun j => (alignedCoefficients_norm f j).le)).continuous_eval le_rfl
  have hpair := alignedCoefficients_pair f hf.measurable
    (Filter.Eventually.of_forall (fun x => (hmag x).le))
  have hre : (∫ x in (0:ℝ)..1, (f x*conj (H x)).re) = G := by
    have hi : IntervalIntegrable (fun x => f x*conj (H x)) volume 0 1 :=
      (hf.mul hH.star).intervalIntegrable _ _
    have h' := Complex.reCLM.intervalIntegral_comp_comm hi
    exact h'.trans (congrArg Complex.re hpair)
  have hpoint (x : ℝ) : ‖H x-(G:ℂ)*f x‖^2 =
      ‖H x‖^2 + G^2 - 2*G*(f x*conj (H x)).re := by
    rw [← Complex.normSq_eq_norm_sq (H x-(G:ℂ)*f x),Complex.normSq_sub,
      Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq (H x),
      Complex.normSq_eq_norm_sq (f x),hmag]
    simp only [one_pow,mul_one,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero,Complex.conj_re,Complex.conj_im]
    ring
  simp_rw [show ∀ x : ℝ, ‖eval (alignedCoefficients f) x - (weightedScore f:ℂ)*f x‖^2 =
    ‖H x‖^2+G^2-2*G*(f x*conj (H x)).re from hpoint]
  have hRe : IntervalIntegrable (fun x => (f x*conj (H x)).re) volume 0 1 :=
    (Complex.continuous_re.comp (hf.mul hH.star)).intervalIntegrable _ _
  have hAbs : IntervalIntegrable (fun x => ‖H x‖^2) volume 0 1 :=
    (hH.norm.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hAbs.add intervalIntegrable_const)
    (hRe.const_mul _), intervalIntegral.integral_add hAbs
    intervalIntegrable_const,intervalIntegral.integral_const_mul,hre,
    intervalIntegral.integral_const,sub_zero,one_smul]
  change (∫ x in (0:ℝ)..1, ‖eval (alignedCoefficients f) x‖^2)+G^2-2*G*G ≤ _
  rw [aligned_weighted_energy,offPeakL2,Real.sq_sqrt (tsum_nonneg fun j => by split_ifs <;> positivity)]
  have hw (j : ℤ) : w j ≤ mass :=
    weight_summable.le_tsum j fun k _ => weight_nonneg k
  have hs := (weight_summable.mul_left mass).of_nonneg_of_le
    (fun j => sq_nonneg (w j)) (fun j => by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hw j) (weight_nonneg j))
  rw [hs.tsum_eq_add_tsum_ite 1]
  have hGW : W^2 ≤ G^2 := pow_le_pow_left₀ (weight_nonneg 1) hG _
  change w 1^2 ≤ G^2 at hGW
  nlinarith only [hGW]

end KAM.III.Profile
