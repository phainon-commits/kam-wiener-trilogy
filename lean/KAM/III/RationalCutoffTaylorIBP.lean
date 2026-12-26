import KAM.III.RationalCutoffIBP
import KAM.III.RationalFastTaylor

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set Polynomial MeasureTheory intervalIntegral

theorem rationalReciprocal_times {χ : ℝ → ℝ} {η t : ℝ}
    (hOne : ∀ x, |x| ≤ 1 → χ x=1) :
    rationalReciprocal χ η t*t=1-χ (t/η) := by
  by_cases ht : t=0
  · subst t
    simp [rationalReciprocal,hOne]
  · exact div_mul_cancel₀ _ ht

theorem rationalReciprocal_derivative_continuous {χ χ' : ℝ → ℝ} {η : ℝ}
    (hη : 0 < η) (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hc : Continuous χ')
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) :
    Continuous (rationalReciprocalDerivative χ χ' η) := by
  have hχc : Continuous χ := continuous_iff_continuousAt.mpr fun t => (hχ t).continuousAt
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t=0
  · subst t
    have he : rationalReciprocalDerivative χ χ' η =ᶠ[nhds 0] (fun _ => 0) := by
      filter_upwards [Ioo_mem_nhds (show -η < (0:ℝ) by linarith) hη] with u hu
      have hU : |u/η| < 1 := by
        rw [abs_div,abs_of_pos hη,div_lt_iff₀ hη,one_mul]
        exact abs_lt.mpr ⟨hu.1,hu.2⟩
      have hNear : χ =ᶠ[nhds (u/η)] (fun _ => 1) := by
        have hopen := isOpen_lt continuous_abs (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
        filter_upwards [hopen.mem_nhds hU] with y hy
        exact hOne y (le_of_lt (show |y| < 1 from hy))
      have hc' := (hχ (u/η)).unique
        ((hasDerivAt_const (x := u/η) (c := (1:ℝ))).congr_of_eventuallyEq hNear)
      simp [rationalReciprocalDerivative,hc',hOne _ hU.le]
    exact continuousAt_const.congr he.symm
  · unfold rationalReciprocalDerivative
    exact ((((hc.comp (continuous_id.div_const η)).div_const η).neg.mul continuous_id).sub
      (continuous_const.sub (hχc.comp (continuous_id.div_const η)))).continuousAt.div
      ((continuous_id.pow 2).continuousAt) (pow_ne_zero 2 ht)

theorem rational_cutoff_taylor_ibp {χ χ' φ : ℝ → ℝ} {A A' : ℝ → ℂ}
    {a b η Λ M K E : ℝ} (hab : a ≤ b) (hη : 0 < η) (hΛ : 0 < Λ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχc : Continuous χ')
    (hχB : ∀ t, |χ t| ≤ 1) (hχD : ∀ t, |χ' t| ≤ K)
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    (D D' : ℝ → ℝ) (T : ℝ[X]) (hA : ∀ x, HasDerivAt A (A' x) x) (hAc : Continuous A')
    (hφ : ∀ x, HasDerivAt φ (Λ*D x) x)
    (hD : ∀ x, HasDerivAt D (D' x) x) (hDc : Continuous D')
    (hB : ∀ x ∈ Icc a b, ‖A x‖ ≤ M)
    (hT : ∀ x ∈ Icc a b, |D x-T.eval x| ≤ η)
    (hT' : ∀ x ∈ Icc a b, |D' x-T.derivative.eval x| ≤ E)
    (hS : (b-a)*E ≤ η) :
    ‖∫ x in a..b, ((1-χ (D x/η):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)‖ ≤
      (2*M*(2/η)+M*((10*K+10)*(3*(T.natDegree+1)*Real.pi+1)/η)
        +(2/η)*(∫ x in a..b, ‖A' x‖))/(‖mode 1‖*Λ) := by
  have hDc₀ : Continuous D := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  let R := fun x => rationalReciprocal χ η (D x)
  let R' := fun x => rationalReciprocalDerivative χ χ' η (D x)*D' x
  have hRd (x : ℝ) : HasDerivAt R (R' x) x :=
    (rationalReciprocal_hasDeriv hη hχ hOne (D x)).comp x (hD x)
  have hRc : Continuous R' :=
    ((rationalReciprocal_derivative_continuous hη hχ hχc hOne).comp hDc₀).mul hDc
  have hI := rationalReciprocal_taylor_bound T hab hη hK hE hχ hχB hχD hOne hZero
    hT hT' hS (hRc.abs.intervalIntegrable _ _)
  exact rational_cutoff_ibp hab hΛ hM (by positivity) hA hAc hφ hDc₀ hRd hRc
    (fun _ _ => rationalReciprocal_times hOne) hB
    (fun _ _ => rationalReciprocal_bound hη hχB hOne _) hI

end KAM.III
