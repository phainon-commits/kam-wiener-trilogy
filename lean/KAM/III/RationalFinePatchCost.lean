import KAM.III.RationalFineCharge
import KAM.III.RationalFineLocal
import KAM.III.RationalWeightedKernel
import KAM.III.RationalSmoothCutoff

noncomputable section
namespace KAM.III
open KAM.I.Strip Set MeasureTheory

theorem rational_fine_patch_cost {χ χ' φ : ℝ → ℝ} {A A' : ℝ → ℂ}
    {η₀ η₁ Λ M K C₅ a b F V : ℝ}
    (hη : 0 < η₁) (hη' : η₁ ≤ η₀) (hΛ : 0 < Λ) (hF : 0 < F)
    (hab : a ≤ b) (hlen : (b-a)*F ≤ 1) (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 0 ≤ C₅)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχc : Continuous χ')
    (hχB : ∀ t, |χ t| ≤ 1) (hχD : ∀ t, |χ' t| ≤ K)
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    (D : ℕ → ℝ → ℝ) (hA : ∀ x, HasDerivAt A (A' x) x) (hAc : Continuous A')
    (hφ : ∀ x, HasDerivAt φ (Λ*D 0 x) x)
    (hD : ∀ k ≤ 4, ∀ x, HasDerivAt (D k) (D (k+1) x) x)
    (hB : ∀ x ∈ Icc a b, ‖A x‖ ≤ M)
    (hC₅ : ∀ x ∈ Icc a b, |D 5 x| ≤ C₅) (hwidth : C₅/F^5 ≤ η₁)
    (hV : (∫ x in a..b, ‖A' x‖) ≤ V) :
    ‖∫ x in a..b, ((χ (D 0 x/η₀)-χ (D 0 x/η₁):ℝ):ℂ)*A x*KAM.II.Packet.waveR (φ x)‖ ≤
      (4*(rationalIBPCost M K+V))/(η₁*(‖mode 1‖*Λ)) := by
  have H := rational_nested_cutoff_uniform_ibp hη hη' hΛ hF hab hM hK hC hχ hχc hχB hχD
    hOne hZero D hA hAc hφ hD hB hC₅ hwidth
  have h0 : 0 ≤ rationalIBPCost M K := by unfold rationalIBPCost; positivity
  have h1 := mul_le_mul_of_nonneg_right (add_le_add_right hlen 1) h0
  refine H.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h1,hV]) (by positivity)

theorem rational_fine_patch_zero {χ : ℝ → ℝ} {D : ℝ → ℝ} {η₀ η₁ a b : ℝ}
    (hη : 0 < η₁) (hη' : η₁ ≤ η₀)
    (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    (hOut : ∀ z ∈ Icc a b, 2*η₀ ≤ |D z|) :
    ∀ z ∈ Icc a b, χ (D z/η₀)-χ (D z/η₁)=0 := by
  have hη₀ := hη.trans_le hη'
  intro z hz
  have H (η : ℝ) (h₀ : 0 < η) (h₁ : η ≤ η₀) : 2 ≤ |D z/η| := by
    rw [abs_div,abs_of_pos h₀,le_div_iff₀ h₀]
    linarith only [hOut z hz,h₁]
  rw [hZero _ (H η₀ hη₀ le_rfl),hZero _ (H η₁ hη hη'),sub_zero]

end KAM.III
