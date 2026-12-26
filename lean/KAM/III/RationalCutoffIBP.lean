import KAM.III.RationalReciprocalTaylor
import KAM.II.PacketLocal

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set MeasureTheory intervalIntegral

theorem rational_cutoff_ibp {χ D φ : ℝ → ℝ} {A A' : ℝ → ℂ} {R R' : ℝ → ℝ}
    {a b η Λ M N V : ℝ} (hab : a ≤ b) (hΛ : 0 < Λ)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hA : ∀ x, HasDerivAt A (A' x) x) (hAc : Continuous A')
    (hφ : ∀ x, HasDerivAt φ (Λ*D x) x) (hDc : Continuous D)
    (hR : ∀ x, HasDerivAt R (R' x) x) (hRc : Continuous R')
    (he : ∀ x ∈ Icc a b, R x*D x=1-χ (D x/η))
    (hB : ∀ x ∈ Icc a b, ‖A x‖ ≤ M)
    (hS : ∀ x ∈ Icc a b, |R x| ≤ N)
    (hV : (∫ x in a..b, |R' x|) ≤ V) :
    ‖∫ x in a..b, ((1-χ (D x/η):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)‖ ≤
      (2*M*N+M*V+N*(∫ x in a..b, ‖A' x‖))/(‖mode 1‖*Λ) := by
  let E := fun x => KAM.II.Packet.waveR (φ x)
  let E' := fun x => mode 1*((Λ*D x:ℝ):ℂ)*E x
  let B := fun x => (R x:ℂ)*A x
  let B' := fun x => (R' x:ℂ)*A x+(R x:ℂ)*A' x
  have hBd (x : ℝ) : HasDerivAt B (B' x) x := ((hR x).ofReal_comp).mul (hA x)
  have hEd (x : ℝ) : HasDerivAt E (E' x) x := KAM.II.Packet.waveR_deriv (hφ x)
  have hBc : Continuous B := continuous_iff_continuousAt.mpr (fun x => (hBd x).continuousAt)
  have hEc : Continuous E := continuous_iff_continuousAt.mpr (fun x => (hEd x).continuousAt)
  have hAc₀ : Continuous A := continuous_iff_continuousAt.mpr (fun x => (hA x).continuousAt)
  have hRc₀ : Continuous R := continuous_iff_continuousAt.mpr (fun x => (hR x).continuousAt)
  have hBc' : Continuous B' :=
    ((Complex.continuous_ofReal.comp hRc).mul hAc₀).add
      ((Complex.continuous_ofReal.comp hRc₀).mul hAc)
  have hEc' : Continuous E' :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (hDc.const_mul Λ))).mul hEc
  have hNorm (x : ℝ) : ‖E x‖=1 := KAM.II.Packet.waveR_norm _
  have hDen : 0 < ‖mode 1‖*Λ := by
    rw [norm_mode]
    norm_num
    positivity
  have hDeq : ‖mode 1*(Λ:ℂ)‖=‖mode 1‖*Λ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΛ]
  let c := mode 1*(Λ:ℂ)
  have hc : c ≠ 0 := norm_pos_iff.mp (by simpa only [c,hDeq] using hDen)
  have hid : (∫ x in a..b, ((1-χ (D x/η):ℝ):ℂ)*A x*E x) =
      c⁻¹*(∫ x in a..b, B x*E' x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hh : (R x:ℂ)*(D x:ℂ)=((1-χ (D x/η):ℝ):ℂ) := by exact_mod_cast he x hx
    change ((1-χ (D x/η):ℝ):ℂ)*A x*E x=c⁻¹*(B x*E' x)
    rw [← hh]
    simp only [B,E',Complex.ofReal_mul]
    calc
      _ = (R x:ℂ)*(D x:ℂ)*A x*E x := rfl
      _ = c⁻¹*c*((R x:ℂ)*(D x:ℂ)*A x*E x) := by rw [inv_mul_cancel₀ hc,one_mul]
      _ = _ := by unfold c; ring
  rw [hid,norm_mul,norm_inv,hDeq]
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) hBc.continuousOn hEc.continuousOn (fun x _ => hBd x)
    (fun x _ => hEd x) (hBc'.intervalIntegrable _ _) (hEc'.intervalIntegrable _ _)
  have hboundary (x : ℝ) (hx : x ∈ Icc a b) : ‖B x*E x‖ ≤ M*N := by
    rw [norm_mul,hNorm,mul_one]
    simp only [B,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (hS x hx) (hB x hx) (norm_nonneg _) hN).trans_eq (mul_comm _ _)
  have hInt : ‖∫ x in a..b, B' x*E x‖ ≤ M*V+N*(∫ x in a..b, ‖A' x‖) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    simp_rw [norm_mul,hNorm,mul_one]
    calc
      _ ≤ ∫ x in a..b, M* |R' x|+N*‖A' x‖ := by
        apply intervalIntegral.integral_mono_on hab (hBc'.norm.intervalIntegrable _ _)
          (((hRc.abs.const_mul M).add (hAc.norm.const_mul N)).intervalIntegrable _ _)
        intro x hx
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        change |R' x| *‖A x‖+|R x| *‖A' x‖ ≤ M* |R' x|+N*‖A' x‖
        rw [mul_comm M]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hS x hx) (norm_nonneg _))
      _ ≤ _ := by
        rw [intervalIntegral.integral_add ((hRc.abs.const_mul M).intervalIntegrable _ _)
          ((hAc.norm.const_mul N).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hV hM) le_rfl
  rw [hIBP]
  have hb := hboundary b ⟨hab,le_rfl⟩
  have ha := hboundary a ⟨le_rfl,hab⟩
  apply (le_div_iff₀ hDen).2
  rw [mul_comm _ (‖mode 1‖*Λ),← mul_assoc,mul_inv_cancel₀ hDen.ne',one_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hb ha)) hInt) |>.trans (by linarith)

end KAM.III
