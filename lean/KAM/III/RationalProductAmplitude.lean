import KAM.III.RationalWeightProduct

noncomputable section
namespace KAM.III
open Set MeasureTheory KAM.I.Strip

theorem rational_product_amplitude_data {a a' g g' : ℝ → ℝ} {S l r V E : ℝ}
    (ha : ∀ z, HasDerivAt a (a' z) z) (ha' : Continuous a') (haB : ∀ z, |a z| ≤ 1)
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : Continuous g') (hgB : ∀ z ∈ Icc l r, |g' z| ≤ E)
    (hlr : l ≤ r) (hV : (∫ z in l..r, |rationalWeightProductDeriv a a' S z|) ≤ V) :
    let A := rationalAmplitude (rationalWeightProduct a S) g
    let A' := rationalAmplitudeDeriv (rationalWeightProduct a S)
      (rationalWeightProductDeriv a a' S) g g'
    (∀ z, HasDerivAt A (A' z) z) ∧ Continuous A' ∧ (∀ z, ‖A z‖ ≤ 1) ∧
      (∫ z in l..r, ‖A' z‖) ≤ V+(r-l)*(‖mode 1‖*E) := by
  dsimp only
  let b := rationalWeightProduct a S
  let b' := rationalWeightProductDeriv a a' S
  let A := rationalAmplitude b g
  let A' := rationalAmplitudeDeriv b b' g g'
  have ha₀ : Continuous a := continuous_iff_continuousAt.mpr (fun z => (ha z).continuousAt)
  have hwave : Continuous (fun x => KAM.II.Packet.waveR (g x)) :=
    continuous_iff_continuousAt.mpr (fun z => (KAM.II.Packet.waveR_deriv (hg z)).continuousAt)
  have hb : ∀ z, |b z| ≤ 1 := by
    intro z
    simp only [b,rationalWeightProduct,abs_mul]
    exact mul_le_one₀ (haB _) (abs_nonneg _) (haB _)
  have hbc : Continuous b := (ha₀.comp (continuous_id.add_const S)).mul ha₀
  have hb' : Continuous b' := ((ha'.comp (continuous_id.add_const S)).mul ha₀).add
    ((ha₀.comp (continuous_id.add_const S)).mul ha')
  have hAc : Continuous A' :=
    ((Complex.continuous_ofReal.comp hb').mul hwave).add
      ((Complex.continuous_ofReal.comp hbc).mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp hg')).mul hwave))
  exact ⟨fun z => rationalAmplitude_hasDeriv (rationalWeightProduct_hasDeriv ha S z) (hg z),hAc,
    fun z => (rationalAmplitude_norm b g z).le.trans (hb z),
    rationalAmplitude_integrated_deriv hlr (fun z _ => hb z) hgB hAc hb' hV⟩

end KAM.III
