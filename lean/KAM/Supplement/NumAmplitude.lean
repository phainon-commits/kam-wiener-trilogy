import KAM.Supplement.NumBesselDeriv

/-! Exclusion of large first-harmonic amplitudes using the first two Bessel coefficients. -/
noncomputable section
namespace KAM.Supplement

open KAM.III.Profile KAM.I.Strip MeasureTheory Set

theorem modeBessel_J0_add_J2 (z : ℝ) :
    z*(besselJ 0 z+besselJ 2 z) = 2*besselJ 1 z := by
  let F : ℝ → ℂ := phaseExp (cosinePhase z)
  let A : ℝ → ℂ := fun x => wave 1 x-wave (-1) x
  let C : ℝ → ℂ := fun x => wave 1 x+wave (-1) x
  let d : ℂ := (Real.pi:ℂ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hF : Continuous F := by
    unfold F phaseExp
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (cosinePhase z).continuous).mul continuous_const)
  have ha : Continuous A := (wave_continuous _).sub (wave_continuous _)
  have hc : Continuous C := (wave_continuous _).add (wave_continuous _)
  have hw (j : ℤ) (x : ℝ) : HasDerivAt (fun y : ℝ => wave j y) (mode j*wave j x) x :=
    (KAM.II.wave_deriv_lag j (x:ℂ)).comp_ofReal
  have hmplus : mode 1 = 2*d*Complex.I := by simp [mode,d]
  have hmminus : mode (-1) = -(2*d*Complex.I) := by simp [mode,d]
  have hda (x : ℝ) : HasDerivAt A (2*d*Complex.I*C x) x := by
    unfold A
    convert (hw 1 x).sub (hw (-1) x) using 1 <;> try rfl
    rw [hmplus,hmminus]
    unfold C
    ring
  have hdF (x : ℝ) : HasDerivAt F (-d*(z:ℂ)*F x*A x) x := by
    have hC (y : ℝ) : ((cosinePhase z).val y:ℂ)*Complex.I =
        (z:ℂ)*Complex.I/2*C y := by
      rw [cosinePhase_val,Complex.ofReal_mul,modeHarmonic_pair]
      unfold C
      ring
    have hdC := ((hw 1 x).add (hw (-1) x)).const_mul ((z:ℂ)*Complex.I/2)
    have hD : HasDerivAt (fun y => ((cosinePhase z).val y:ℂ)*Complex.I)
        (-d*(z:ℂ)*A x) x := by
      simp_rw [hC]
      convert hdC using 1 <;> try rfl
      rw [hmplus,hmminus]
      unfold A
      rw [show (z:ℂ)*Complex.I/2*(2*d*Complex.I*wave 1 x+
        -(2*d*Complex.I)*wave (-1) x) = (z:ℂ)*d*Complex.I^2*(wave 1 x-wave (-1) x) by ring,
        Complex.I_sq]
      ring
    convert hD.cexp using 1 <;> try rfl
    change -d*(z:ℂ)*F x*A x = F x*(-d*(z:ℂ)*A x)
    ring
  let G : ℝ → ℂ := fun x => 2*d*Complex.I*(F x*C x)+(-d*(z:ℂ))*(F x*(A x)^2)
  have hG : Continuous G := ((hF.mul hc).const_mul _).add ((hF.mul (ha.pow 2)).const_mul _)
  have hder (x : ℝ) : HasDerivAt (fun y => F y*A y) (G x) x := by
    convert (hdF x).mul (hda x) using 1 <;> try rfl
    unfold G
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun x _ => hder x) (hG.intervalIntegrable _ _)
  have hzA (x : ℝ) (h : x=0 ∨ x=1) : A x=0 := by
    rcases h with rfl|rfl <;> simp [A,wave_zero,wave_one]
  rw [hzA _ (Or.inr rfl),hzA _ (Or.inl rfl),mul_zero,mul_zero,sub_zero] at hi
  have hAsq (x : ℝ) : (A x)^2 = wave 2 x+wave (-2) x-2 := by
    unfold A
    have h₂ : (wave 1 x)^2 = wave 2 x := by rw [pow_two,← wave_add]; rfl
    have hnegTwo : (wave (-1) x)^2 = wave (-2) x := by rw [pow_two,← wave_add]; rfl
    have h₀ : wave 1 x*wave (-1) x=1 := by rw [← wave_add]; simp
    linear_combination h₂+hnegTwo-2*h₀
  have hfint (k : ℤ) : IntervalIntegrable (fun x => F x*wave k x) volume 0 1 :=
    (hF.mul (wave_continuous _)).intervalIntegrable _ _
  have exe (k : ℤ) : (∫ x in (0:ℝ)..1, F x*wave k x) = harmonicDerivative 0 (-k) z := by
    rw [harmonicDerivative_zero,unitCoeff]
    simp [F]
  have he (x : ℝ) : F x * C x = F x*wave 1 x+F x*wave (-1) x := by unfold C; ring
  have he' (x : ℝ) : F x*(A x)^2 = F x*wave 2 x+F x*wave (-2) x-2*F x := by
    rw [hAsq]
    ring
  unfold G at hi
  have hi₁ : IntervalIntegrable (fun y => 2*d*Complex.I*(F y*C y)) volume 0 1 :=
    ((hF.mul hc).const_mul (2*d*Complex.I)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun y => (-d*(z:ℂ))*(F y*(A y)^2)) volume 0 1 :=
    ((hF.mul (ha.pow 2)).const_mul (-d*(z:ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi₁ hi₂] at hi
  simp_rw [intervalIntegral.integral_const_mul,he,he'] at hi
  have hFint := hF.intervalIntegrable (μ:=volume) (0:ℝ) 1
  rw [intervalIntegral.integral_add (hfint 1) (hfint (-1)),
    intervalIntegral.integral_sub ((hfint 2).add (hfint (-2))) (hFint.const_mul 2),
    intervalIntegral.integral_add (hfint 2) (hfint (-2)),
    intervalIntegral.integral_const_mul] at hi
  have hZero : (∫ x in (0:ℝ)..1, F x) = harmonicDerivative 0 0 z := by
    rw [harmonicDerivative_zero,unitCoeff,neg_zero]
    simp [F,wave_zero_mode]
  rw [exe,exe,exe,exe,hZero] at hi
  simp_rw [modeHarmonic_zero] at hi
  norm_num [Complex.I_sq] at hi
  have hh : d*(2*((z*(besselJ 0 z+besselJ 2 z) - 2*besselJ 1 z:ℝ):ℂ)) = 0 := by
    push_cast
    linear_combination hi - 4*d*(besselJ 1 z:ℂ)*Complex.I_sq
  have hh' : ((z*(besselJ 0 z+besselJ 2 z) - 2*besselJ 1 z:ℝ):ℂ) = 0 := by
    rcases mul_eq_zero.mp hh with h|h
    · exact (hd h).elim
    · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  exact sub_eq_zero.mp (by exact_mod_cast hh')

theorem modeBessel_energy_antitone :
    AntitoneOn (fun z => (besselJ 0 z)^2+(besselJ 1 z)^2) (Ici (0:ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr fun z =>
      (((modeJ0_hasDeriv z).pow 2).add ((modeJ1_hasDeriv z).pow 2)).continuousAt)
  · intro z _
    exact (((modeJ0_hasDeriv z).pow 2).add ((modeJ1_hasDeriv z).pow 2)).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Ici,mem_Ioi] at hz
    have hdiff : HasDerivAt (fun t => besselJ 0 t ^ 2 + besselJ 1 t ^ 2)
        (2*besselJ 0 z*(-besselJ 1 z)+2*besselJ 1 z*((besselJ 0 z-besselJ 2 z)/2)) z := by
      convert ((modeJ0_hasDeriv z).pow 2).add ((modeJ1_hasDeriv z).pow 2) using 1 <;>
        first | rfl | norm_num
    rw [hdiff.deriv]
    have h := modeBessel_J0_add_J2 z
    have hf : besselJ 0 z+besselJ 2 z = 2*besselJ 1 z/z :=
      (eq_div_iff hz.ne').mpr (by linarith only [h])
    have hterm : 2*besselJ 0 z*(-besselJ 1 z) +
        2*besselJ 1 z*((besselJ 0 z-besselJ 2 z)/2) = -(2*(besselJ 1 z)^2/z) := by
      calc
        _ = -(besselJ 1 z*(besselJ 0 z+besselJ 2 z)) := by ring
        _ = _ := by rw [hf]; ring
    rw [hterm]
    exact neg_nonpos.mpr (by positivity)

theorem modeBessel_J0_le_large {z : ℝ} (hz : 1 ≤ z) : |besselJ 0 z| ≤ 0.8 := by
  by_cases h : z ≤ 1.5
  · have hmono : AntitoneOn (besselJ 0) (Icc (1:ℝ) 1.5) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x =>
          (modeJ0_hasDeriv x).continuousAt)
      · intro x _
        exact (modeJ0_hasDeriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(modeJ0_hasDeriv x).deriv]
        exact neg_nonpos.mpr (modeBessel_head (zero_le_one.trans hx'.1) hx'.2 1).1
    rw [abs_of_nonneg (modeBessel_head (zero_le_one.trans hz) h 0).1]
    refine (hmono (by norm_num) ⟨hz,h⟩ hz).trans ?_
    exact (modeBessel_bounds (by norm_num : 0 ≤ (1:ℝ)) (by norm_num) 0 1).2.trans
      (by norm_num [modeBesselPartial,besselTerm,Finset.sum_range_succ,Nat.factorial_succ])
  · have hc := modeBessel_energy_antitone (show (1.5:ℝ) ∈ Ici 0 by norm_num)
      (show z ∈ Ici 0 from zero_le_one.trans hz) (le_of_not_ge h)
    have h₀ := modeBessel_head (by norm_num : 0 ≤ (1.5:ℝ)) le_rfl 0
    have h₁ := modeBessel_head (by norm_num : 0 ≤ (1.5:ℝ)) le_rfl 1
    have h₀' : besselJ 0 1.5 ≤ 0.519 := by
      exact (modeBessel_bounds (by norm_num : 0 ≤ (1.5:ℝ)) le_rfl 0 1).2.trans
        (by norm_num [modeBesselPartial,besselTerm,Finset.sum_range_succ,Nat.factorial_succ])
    have h₁' : besselJ 1 1.5 ≤ 0.561 := by
      exact (modeBessel_bounds (by norm_num : 0 ≤ (1.5:ℝ)) le_rfl 1 1).2.trans
        (by norm_num [modeBesselPartial,besselTerm,Finset.sum_range_succ,Nat.factorial_succ])
    have hs₀ := pow_le_pow_left₀ h₀.1 h₀' 2
    have hs₁ := pow_le_pow_left₀ h₁.1 h₁' 2
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [hc,hs₀,hs₁,sq_nonneg (besselJ 1 z)]

end KAM.Supplement
