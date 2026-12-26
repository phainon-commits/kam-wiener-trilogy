import KAM.III.RationalCutoffUniform

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Set MeasureTheory intervalIntegral

theorem rational_nested_cutoff_uniform_ibp {χ χ' φ : ℝ → ℝ} {A A' : ℝ → ℂ}
    {η₀ η₁ Λ M K C₅ a b F : ℝ} (hη : 0 < η₁) (hη' : η₁ ≤ η₀)
    (hΛ : 0 < Λ) (hF : 0 < F) (hab : a ≤ b)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C₅)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχc : Continuous χ')
    (hχB : ∀ t, |χ t| ≤ 1) (hχD : ∀ t, |χ' t| ≤ K)
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    (D : ℕ → ℝ → ℝ) (hA : ∀ x, HasDerivAt A (A' x) x) (hAc : Continuous A')
    (hφ : ∀ x, HasDerivAt φ (Λ*D 0 x) x)
    (hD : ∀ k ≤ 4, ∀ x, HasDerivAt (D k) (D (k+1) x) x)
    (hB : ∀ x ∈ Icc a b, ‖A x‖ ≤ M)
    (hC₅ : ∀ x ∈ Icc a b, |D 5 x| ≤ C₅)
    (hwidth : C₅/(F^5) ≤ η₁) :
    ‖∫ x in a..b, ((χ (D 0 x/η₀)-χ (D 0 x/η₁):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)‖ ≤
      2*((((b-a)*F+1)*rationalIBPCost M K+2*(∫ x in a..b, ‖A' x‖))/(η₁*(‖mode 1‖*Λ))) := by
  let I := fun η x => ((1-χ (D 0 x/η):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)
  have hχ₀ : Continuous χ := continuous_iff_continuousAt.mpr (fun x => (hχ x).continuousAt)
  have hD₀ : Continuous (D 0) := continuous_iff_continuousAt.mpr (fun x => (hD 0 (by norm_num) x).continuousAt)
  have hAc₀ : Continuous A := continuous_iff_continuousAt.mpr (fun x => (hA x).continuousAt)
  have hEc : Continuous (fun x => KAM.II.Packet.waveR (φ x)) :=
    continuous_iff_continuousAt.mpr (fun x => (KAM.II.Packet.waveR_deriv (hφ x)).continuousAt)
  have hI (η : ℝ) : Continuous (I η) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub
      (hχ₀.comp (hD₀.div_const η)))).mul hAc₀).mul hEc
  have hEq : (∫ x in a..b, ((χ (D 0 x/η₀)-χ (D 0 x/η₁):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)) =
      (∫ x in a..b, I η₁ x)-(∫ x in a..b, I η₀ x) := by
    rw [← intervalIntegral.integral_sub ((hI η₁).intervalIntegrable _ _) ((hI η₀).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    change ((χ (D 0 x/η₀)-χ (D 0 x/η₁):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)=I η₁ x-I η₀ x
    simp only [I,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  let V := ((b-a)*F+1)*rationalIBPCost M K+2*(∫ x in a..b, ‖A' x‖)
  have hV : 0 ≤ V := by
    have HI : 0 ≤ ∫ x in a..b, ‖A' x‖ :=
      intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
    have hC₀ : 0 ≤ rationalIBPCost M K := by unfold rationalIBPCost; positivity
    dsimp [V]
    positivity
  have hη₀ := hη.trans_le hη'
  have hDen : 0 < ‖mode 1‖*Λ := by rw [norm_mode]; norm_num; positivity
  have hIBP (η : ℝ) (h : 0 < η) (hw : C₅/F^5 ≤ η) : ‖∫ x in a..b, I η x‖ ≤ V/(η*(‖mode 1‖*Λ)) :=
    rational_cutoff_uniform_ibp h hΛ hF hab hM hK hC hχ hχc hχB hχD hOne hZero
      D hA hAc hφ hD hB hC₅ hw
  have H : V/(η₀*(‖mode 1‖*Λ)) ≤ V/(η₁*(‖mode 1‖*Λ)) :=
    div_le_div_of_nonneg_left hV (mul_pos hη hDen) (mul_le_mul_of_nonneg_right hη' hDen.le)
  rw [hEq,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hIBP η₁ hη hwidth)
    ((hIBP η₀ hη₀ (hwidth.trans hη')).trans H))

end KAM.III
