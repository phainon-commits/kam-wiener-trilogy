import KAM.III.ProfileDerivative

/-! The quadratic Fourier tail of a smooth periodic multiplier. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set

theorem periodic_fourier_derivative {G V : ℝ → ℂ} (h : ∀ x, HasDerivAt G (V x) x)
    (hV : Continuous V) (hP : G 1 = G 0) (j : ℤ) :
    unitCoeff V j = mode j*unitCoeff G j := by
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have hw (x : ℝ) : HasDerivAt (fun z : ℝ => wave (-j) z) (mode (-j)*wave (-j) x) x :=
    (KAM.II.wave_deriv_lag (-j) (x:ℂ)).comp_ofReal
  have hC : Continuous (fun x : ℝ => mode (-j)*wave (-j) x) :=
    continuous_const.mul (wave_continuous _)
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (hG.continuousOn : ContinuousOn G (uIcc (0:ℝ) 1)) (wave_continuous (-j)).continuousOn
    (fun z _ => h z) (fun z _ => hw z) (hV.intervalIntegrable _ _) (hC.intervalIntegrable _ _)
  have he (x : ℝ) : G x*(mode (-j)*wave (-j) x) = mode (-j)*(G x*wave (-j) x) := by ring
  simp_rw [he,intervalIntegral.integral_const_mul,hP,Complex.ofReal_one,Complex.ofReal_zero,
    wave_one,wave_zero,mul_one,sub_self,zero_sub] at hp
  change mode (-j)*unitCoeff G j = -(unitCoeff V j) at hp
  have hn : mode (-j) = -mode j := by unfold mode; push_cast; ring
  rw [hn,neg_mul,neg_inj] at hp
  exact hp.symm

theorem periodic_fourier_quadratic {G V A : ℝ → ℂ}
    (h : ∀ x, HasDerivAt G (V x) x) (h' : ∀ x, HasDerivAt V (A x) x)
    (hc : Continuous A) (hG : G 1 = G 0) (hV : V 1 = V 0)
    {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) {j : ℤ} (hj : j ≠ 0) :
    ‖unitCoeff G j‖ ≤ M/(4*Real.pi^2*(j:ℝ)^2) := by
  have hV' : Continuous V := continuous_iff_continuousAt.mpr fun x => (h' x).continuousAt
  have he := periodic_fourier_derivative h' hc hV j
  rw [periodic_fourier_derivative h hV' hG] at he
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (C:=M) (f:=fun x => A x*wave (-j) x) (fun x _ => by
      simpa [norm_mul,wave_real] using hM x)
  have hbound : ‖unitCoeff A j‖ ≤ M := by simpa [unitCoeff] using hnorm
  rw [he,norm_mul,norm_mul,norm_mode] at hbound
  have hn : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have hden : 0 < 4*Real.pi^2*(j:ℝ)^2 := by positivity
  apply (le_div_iff₀ hden).2
  have hE : ‖unitCoeff G j‖*(4*Real.pi^2*(j:ℝ)^2) =
      (2*Real.pi*|(j:ℝ)|)*((2*Real.pi*|(j:ℝ)|)*‖unitCoeff G j‖) := by
    calc
      _ = ‖unitCoeff G j‖*(4*Real.pi^2*|(j:ℝ)|^2) := by rw [sq_abs]
      _ = _ := by ring
  rw [hE]
  exact hbound

end KAM.III.Profile
