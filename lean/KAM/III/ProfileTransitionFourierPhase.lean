import KAM.III.ProfileTransitionFourierTail

/-! Fourier tail from the second derivative of a budgeted phase. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip KAM.II.Packet MeasureTheory Set Filter Topology

def derivSeq2 (p : Phase) (j : ℤ) : ℂ := mode j * derivSeq p j

def valD2 (p : Phase) (x : ℝ) : ℝ := (eval (derivSeq2 p) x).re

theorem phase_weight_two (j : ℤ) : |(j:ℝ)|^2 ≤ KAM.I.Wiener.weight s j := by
  have hs : (2:ℝ) ≤ s := by norm_num [s,r]
  unfold KAM.I.Wiener.weight
  refine (pow_le_pow_left₀ (abs_nonneg _) (le_max_right (1:ℝ) |(j:ℝ)|) 2).trans ?_
  rw [← Real.rpow_natCast _ 2]
  exact Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hs

theorem derivSeq2_norm_le (p : Phase) (j : ℤ) :
    ‖derivSeq2 p j‖ ≤ (2*Real.pi)^2*(KAM.I.Wiener.weight s j*‖p.seq j‖) := by
  rw [derivSeq2,derivSeq,norm_mul,norm_mul,norm_mode]
  rw [show (2*Real.pi*|(j:ℝ)|)*(2*Real.pi*|(j:ℝ)| *‖p.seq j‖) =
    (2*Real.pi)^2*(|(j:ℝ)| ^ 2 *‖p.seq j‖) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (phase_weight_two j) (norm_nonneg _)) (sq_nonneg _)

theorem derivSeq2_mem (p : Phase) : Mem 0 (derivSeq2 p) := by
  have h := (p.weighted.mul_left ((2*Real.pi)^2)).of_nonneg_of_le
    (fun j => norm_nonneg (derivSeq2 p j)) (derivSeq2_norm_le p)
  change Summable (fun j => KAM.I.Strip.weight 0 j * ‖derivSeq2 p j‖)
  simpa [KAM.I.Strip.weight] using h

theorem phase_deriv_second (p : Phase) (x : ℝ) : HasDerivAt (valD p) (valD2 p x) x := by
  have hd := derivSeq2_mem p
  have hu := tendstoUniformlyOn_tsum (f := fun k (y : ℝ) => derivSeq2 p k * wave k y) (s:=univ)
    (hd.abs_summable le_rfl) (fun k y _ => by simp [wave_real])
  have h := hasDerivAt_of_tendstoUniformlyOn
    (f:=fun S : Finset ℤ => fun y : ℝ => ∑ k ∈ S, derivSeq p k * wave k y)
    isOpen_univ hu
    (Eventually.of_forall fun S y _ => HasDerivAt.fun_sum fun k _ =>
      (deriv_term (derivSeq p) k (y:ℂ)).comp_ofReal)
    (fun y _ => ((derivSeq_mem p).terms (z:=y) (by simp)).of_norm.hasSum)
    (mem_univ x)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem phase_deriv2_bound (p : Phase) (x : ℝ) :
    |valD2 p x| ≤ (2*Real.pi)^2*p.cost := by
  have h := ((derivSeq2_mem p).abs_summable le_rfl).tsum_le_tsum (derivSeq2_norm_le p)
    (p.weighted.mul_left ((2*Real.pi)^2))
  rw [tsum_mul_left] at h
  refine (Complex.abs_re_le_norm _).trans (((derivSeq2_mem p).eval_bound (z:=x) (by simp)).trans ?_)
  change (∑' j, KAM.I.Strip.weight 0 j*‖derivSeq2 p j‖) ≤ _
  simpa [KAM.I.Strip.weight,Phase.cost,KAM.I.Wiener.size] using h

theorem phase_exp_fourier_quadratic (p : Phase) {j : ℤ} (hj : j ≠ 0) :
    ‖unitCoeff (phaseExp p) j‖ ≤ (p.cost^2+p.cost)/(j:ℝ)^2 := by
  let G := phaseExp p
  let U : ℝ → ℂ := fun x => (valD p x:ℂ)*Complex.I
  let V : ℝ → ℂ := fun x => G x*U x
  let A : ℝ → ℂ := fun x => V x*U x+G x*((valD2 p x:ℂ)*Complex.I)
  have hG (x) : HasDerivAt G (V x) x :=
    ((ofReal_deriv (phase_deriv p x)).mul_const Complex.I).cexp
  have hU (x) : HasDerivAt U ((valD2 p x:ℂ)*Complex.I) x :=
    (ofReal_deriv (phase_deriv_second p x)).mul_const Complex.I
  have hV (x) : HasDerivAt V (A x) x := (hG x).mul (hU x)
  have hcG : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have hcV : Continuous V := continuous_iff_continuousAt.mpr fun x => (hV x).continuousAt
  have hcU : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  have hAc : Continuous A := (hcV.mul hcU).add (hcG.mul
    ((Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp ((derivSeq2_mem p).continuous_eval le_rfl))).mul continuous_const))
  have hp : G 1 = G 0 := by simpa only [zero_add] using phase_exp_periodic p 0
  have hvp : V 1 = V 0 := by simp [V,U,hp,valD,eval,wave_one,wave_zero]
  have hA (x) : ‖A x‖ ≤ (2*Real.pi)^2*(p.cost^2+p.cost) := by
    have h₁ := phase_deriv_bound p x
    have h₂ := phase_deriv2_bound p x
    have h₁' := mul_le_mul h₁ h₁ (abs_nonneg _) (by positivity [p.cost_nonneg])
    unfold A V U
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,G,phaseExp_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      mul_one,one_mul]
    nlinarith only [h₁',h₂]
  have h := periodic_fourier_quadratic hG hV hAc hp hvp hA hj
  have hn : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have hb : (2*Real.pi)^2*(p.cost^2+p.cost)/(4*Real.pi^2*(j:ℝ)^2) =
      (p.cost^2+p.cost)/(j:ℝ)^2 := by
    field_simp [Real.pi_ne_zero,hn]
    ring
  exact h.trans_eq hb

end KAM.III.Profile
