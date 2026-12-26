import KAM.III.RationalCorrectionDeriv
import KAM.III.RationalProductAmplitude

noncomputable section
namespace KAM.III
open KAM.I.Strip Set MeasureTheory

theorem rational_phase_product_data {B D : Seq} {a a' gb gd : ℝ → ℝ}
    {U L X τ s l r V F G : ℝ}
    (hU : 0 < U) (hL : 0 ≤ L)
    (ha : ∀ z, HasDerivAt a (a' z) z) (ha' : Continuous a') (haB : ∀ z, |a z| ≤ 1)
    (hb : ∀ z, HasDerivAt (value B) (gb z) z)
    (hd : ∀ z, HasDerivAt (value D) (gd z) z)
    (hbc : Continuous gb) (hdc : Continuous gd)
    (hgb : ∀ z, |gb z| ≤ F) (hgd : ∀ z, |gd z| ≤ G)
    (hlr : l ≤ r) (hV : (∫ z in l..r, |rationalWeightProductDeriv a a' (U*s) z|) ≤ V) :
    let g (z : ℝ) := physicalFastCorrection B L U X (τ+s) z+
      physicalFastCorrection D L U X (τ+s) z
    let A := rationalAmplitude (rationalWeightProduct a (U*s)) g
    ∃ A', (∀ z, HasDerivAt A (A' z) z) ∧ Continuous A' ∧ (∀ z, ‖A z‖ ≤ 1) ∧
      (∫ z in l..r, ‖A' z‖) ≤ V+(r-l)*(‖mode 1‖*((L/U)*(2*(F+G)))) := by
  let t := τ+s
  let g (z : ℝ) := physicalFastCorrection B L U X t z+physicalFastCorrection D L U X t z
  let b' (z : ℝ) := (L/U)*(gb (X+z/U+t)-gb (X+z/U))
  let d' (z : ℝ) := (L/U)*(gd (X+z/U+t)-gd (X+z/U))
  let g' := fun z => b' z+d' z
  have hB z : HasDerivAt (physicalFastCorrection B L U X t) (b' z) z :=
    physicalFastCorrection_hasDeriv hb
  have hD z : HasDerivAt (physicalFastCorrection D L U X t) (d' z) z :=
    physicalFastCorrection_hasDeriv hd
  have hg (z : ℝ) : HasDerivAt g (g' z) z := (hB z).add (hD z)
  have hx : Continuous (fun z : ℝ => X+z/U) := continuous_const.add (continuous_id.div_const U)
  have hc : Continuous g' :=
    (continuous_const.mul ((hbc.comp (hx.add_const t)).sub (hbc.comp hx))).add
      (continuous_const.mul ((hdc.comp (hx.add_const t)).sub (hdc.comp hx)))
  have hgbD (z : ℝ) : |b' z| ≤ (L/U)*(2*F) := by
    rw [← (hB z).deriv]
    exact physicalFastCorrection_deriv_bound hL hU hb hgb
  have hgdD (z : ℝ) : |d' z| ≤ (L/U)*(2*G) := by
    rw [← (hD z).deriv]
    exact physicalFastCorrection_deriv_bound hL hU hd hgd
  have hbound (z : ℝ) (_ : z∈Icc l r) : |g' z| ≤ (L/U)*(2*(F+G)) :=
    ((abs_add_le ..).trans (add_le_add (hgbD z) (hgdD z))).trans_eq (by ring)
  exact ⟨_,rational_product_amplitude_data ha ha' haB hg hc hbound hlr hV⟩

end KAM.III
