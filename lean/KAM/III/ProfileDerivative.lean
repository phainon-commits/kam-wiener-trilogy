import KAM.III.ProfileEnergy

/-! The derivative cost bounds the possible integer shifts at a maximizer. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip KAM.II.Packet MeasureTheory Set Filter Topology

def derivSeq (p : Phase) (j : ℤ) : ℂ := mode j * p.seq j
def valD (p : Phase) (x : ℝ) : ℝ := (eval (derivSeq p) x).re

theorem phase_weight_one (j : ℤ) : |(j:ℝ)| ≤ KAM.I.Wiener.weight s j := by
  have hs : (1:ℝ) ≤ s := by norm_num [s,r]
  rw [KAM.I.Wiener.weight]
  exact (le_max_right (1:ℝ) |(j:ℝ)|).trans
    ((Real.rpow_one (max 1 |(j:ℝ)|)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hs))

theorem derivSeq_norm_le (p : Phase) (j : ℤ) :
    ‖derivSeq p j‖ ≤ (2*Real.pi)*(KAM.I.Wiener.weight s j*‖p.seq j‖) := by
  rw [derivSeq,norm_mul,norm_mode,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (phase_weight_one j) (norm_nonneg _)) (by positivity)

theorem derivSeq_mem (p : Phase) : Mem 0 (derivSeq p) := by
  have h := (p.weighted.mul_left (2*Real.pi)).of_nonneg_of_le
    (fun j => norm_nonneg (derivSeq p j)) (derivSeq_norm_le p)
  change Summable (fun j => KAM.I.Strip.weight 0 j * ‖derivSeq p j‖)
  simpa [KAM.I.Strip.weight] using h

theorem phase_deriv (p : Phase) (x : ℝ) : HasDerivAt p.val (valD p x) x := by
  have hd := derivSeq_mem p
  have hu := tendstoUniformlyOn_tsum (f := fun k (y : ℝ) => derivSeq p k * wave k y) (s:=univ)
    (hd.abs_summable le_rfl) (fun k y _ => by simp [wave_real])
  have h := hasDerivAt_of_tendstoUniformlyOn
    (f:=fun S : Finset ℤ => fun y : ℝ => ∑ k ∈ S, p.seq k * wave k y)
    isOpen_univ hu
    (Eventually.of_forall fun S y _ => HasDerivAt.fun_sum fun k _ =>
      (deriv_term p.seq k (y:ℂ)).comp_ofReal)
    (fun y _ => (p.stripMem.terms (z:=y) (by simp)).of_norm.hasSum)
    (mem_univ x)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem phase_deriv_bound (p : Phase) (x : ℝ) : |valD p x| ≤ (2*Real.pi)*p.cost := by
  have h := ((derivSeq_mem p).abs_summable le_rfl).tsum_le_tsum (derivSeq_norm_le p)
    (p.weighted.mul_left (2*Real.pi))
  rw [tsum_mul_left] at h
  refine (Complex.abs_re_le_norm _).trans (((derivSeq_mem p).eval_bound (z:=x) (by simp)).trans ?_)
  change (∑' j, KAM.I.Strip.weight 0 j*‖derivSeq p j‖) ≤ _
  simpa [KAM.I.Strip.weight,Phase.cost,KAM.I.Wiener.size] using h

theorem phase_exp_periodic (p : Phase) : Function.Periodic (phaseExp p) 1 :=
  fun x => by simp only [phaseExp,p.periodic x]

theorem phase_fourier_deriv (p : Phase) (j : ℤ) :
    |(j:ℝ)| * ‖unitCoeff (phaseExp p) j‖ ≤ p.cost := by
  let G := phaseExp p
  let G' : ℝ → ℂ := fun x => G x*((valD p x:ℂ)*Complex.I)
  have hg (x : ℝ) : HasDerivAt G (G' x) x := by
    exact ((ofReal_deriv (phase_deriv p x)).mul_const Complex.I).cexp
  have hgc : Continuous G := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  have hgp : Continuous G' :=
    hgc.mul ((Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp ((derivSeq_mem p).continuous_eval le_rfl))).mul continuous_const)
  have hw (x : ℝ) : HasDerivAt (fun z : ℝ => wave (-j) z) (mode (-j)*wave (-j) x) x :=
    (KAM.II.wave_deriv_lag (-j) (x:ℂ)).comp_ofReal
  have hwp : Continuous (fun x : ℝ => mode (-j)*wave (-j) x) :=
    continuous_const.mul (wave_continuous _)
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (hgc.continuousOn : ContinuousOn G (uIcc (0:ℝ) 1)) (wave_continuous (-j)).continuousOn
    (fun z _ => hg z) (fun z _ => hw z) (hgp.intervalIntegrable _ _) (hwp.intervalIntegrable _ _)
  have hG : G 1 = G 0 := by simpa only [zero_add] using phase_exp_periodic p 0
  have he (x : ℝ) : G x * (mode (-j)*wave (-j) x) = mode (-j)*(G x*wave (-j) x) := by ring
  simp_rw [he,intervalIntegral.integral_const_mul,hG,Complex.ofReal_one,Complex.ofReal_zero,
    wave_one,wave_zero,mul_one,sub_self,zero_sub] at hp
  have hfx (x : ℝ) : ‖G' x*wave (-j) x‖ ≤ (2*Real.pi)*p.cost := by
    simpa [G',G,phaseExp_norm,wave_real,Complex.norm_real,Real.norm_eq_abs] using phase_deriv_bound p x
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun x => G' x*wave (-j) x) (C:=2*Real.pi*p.cost) (fun x _ => hfx x)
  rw [← norm_neg, ← hp, norm_mul,norm_mode,Int.cast_neg,abs_neg] at hi
  have h := (mul_le_mul_iff_right₀ (show 0 < 2*Real.pi by positivity)).mp
    (show (2*Real.pi)* (|(j:ℝ)| * ‖unitCoeff G j‖) ≤ (2*Real.pi)*p.cost by
      simpa [unitCoeff,mul_assoc] using hi)
  exact h

theorem shift_restriction (p : Phase) (b : ℤ) (hb : W ≤ B b p) :
    b = 1 ∨ |(b:ℝ)-1| < 2*p.cost := by
  by_cases he : b = 1
  · exact Or.inl he
  · right
    have hn : 0 < |((1-b:ℤ):ℝ)| := abs_pos.mpr (by exact_mod_cast (show (1-b:ℤ) ≠ 0 by omega))
    have h := mul_lt_mul_of_pos_left (leading_coefficient p b hb) hn
    have h' := phase_fourier_deriv p (1-b)
    push_cast at h h'
    rw [abs_sub_comm (1:ℝ)] at h h'
    linarith

end KAM.III.Profile
