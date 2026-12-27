import KAM.Supplement.BandRetainedPhase

/-! The retained physical displacement uses the actual slope, actual
source, reciprocal mean and the signed second-difference multiplier. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open scoped ComplexConjugate

def bandPhysicalDisplacement (ω : ℝ) (P d : ℕ) (u b F : Strip.Seq) : Strip.Seq :=
  (b 0) • flat ω (bandRetained P d (conv (Newton.slope u) (compose F u)))

theorem band_flat_coefficient (ω : ℝ) (X : Strip.Seq) (i : ℤ) :
    flat ω X i = -(((chord ω i^2:ℝ):ℂ)⁻¹*X i) := by
  by_cases hi : i=0
  · subst i
    simp [flat,chord,symbol]
  · have hc : conj (wave i ω) = wave i (-(ω:ℂ)) := by
      simp only [wave,← Complex.exp_conj,map_mul,mode,Complex.conj_ofReal,
        Complex.conj_I,mul_neg,neg_mul]
    have hs : symbol (-ω) i = conj (symbol ω i) := by
      rw [symbol,symbol,map_sub,map_one,hc,Complex.ofReal_neg]
    have hProd : symbol ω i*symbol (-ω) i=((chord ω i^2:ℝ):ℂ) := by
      rw [hs,Complex.mul_conj,Complex.normSq_eq_norm_sq,chord]
    simp only [flat,inverse,if_true,if_false,Bool.false_eq_true,solvePlus,solveMinus,
      Coeff.invertOffZero,Coeff.diagonal_apply,Pi.neg_apply,if_neg hi]
    rw [mul_neg,← mul_assoc,← mul_inv_rev,mul_comm (symbol (-ω) i),hProd]

theorem band_physical_coefficient (ω : ℝ) (P d : ℕ) (u b F : Strip.Seq) (i : ℤ) :
    bandPhysicalDisplacement ω P d u b F i =
      let X := conv (Newton.slope u) (compose F u)
      if (P:ℤ) ∣ i ∧ i.natAbs≤d*P then
        -b 0*(((chord ω i^2:ℝ):ℂ)⁻¹*X i) else 0 := by
  dsimp only [bandPhysicalDisplacement,Pi.smul_apply,smul_eq_mul]
  rw [band_flat_coefficient,mul_neg,neg_mul]
  by_cases h₁ : (P:ℤ) ∣ i <;> by_cases h₂ : i.natAbs≤d*P <;>
    simp [bandRetained,bandCut,Lattice.keep,Lattice.multiples,Set.indicator,h₁,h₂]

theorem band_physical_zero_degree (ω : ℝ) (P : ℕ) (u b F : Strip.Seq) :
    bandPhysicalDisplacement ω P 0 u b F=0 := by
  funext i
  have h := band_physical_coefficient ω P 0 u b F i
  by_cases hi : i=0
  · simpa [hi,chord,symbol] using h
  · have hi' : i.natAbs≠0 := by omega
    simpa [hi'] using h

end KAM.Supplement
