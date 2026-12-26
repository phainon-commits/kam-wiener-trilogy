import KAM.I.JetSigns
import KAM.I.JetTriangular
import KAM.I.Chord

/-! The actual inverse multiplier on both top rows. -/
open scoped ComplexConjugate
noncomputable section
namespace KAM.I.Jet
open Strip

def gap (ω : ℝ) (i : ℤ) := (chord ω i ^ 2)⁻¹

theorem gap_nonneg (ω : ℝ) (i : ℤ) : 0 ≤ gap ω i := by unfold gap; positivity

theorem divisor_real (ω : ℝ) (i : ℤ) : divisor ω i = -((chord ω i ^ 2 : ℝ) : ℂ) := by
  have hc : conj (wave i ω) = wave i (-(ω:ℂ)) := by
    simp only [wave,← Complex.exp_conj,map_mul,mode,Complex.conj_ofReal,
      Complex.conj_I,mul_neg,neg_mul]
  have hm : wave i ω * wave i (-(ω:ℂ)) = 1 := by
    rw [← wave_translate,add_neg_cancel,wave_zero]
  rw [chord,symbol,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sub,map_one,hc,divisor]
  rw [sub_mul,mul_sub,hm]
  ring

theorem Top.invert (ω : ℝ) {a : Seq} {i : ℤ} {Z : ℂ} {x : ℝ}
    (h : Top a i Z x) (hi : i ≠ 0) :
    Top (Coeff.invertOffZero (divisor ω) a) i (-Z) (gap ω i*x) := by
  obtain ⟨h,r,hr,e⟩ := h
  refine ⟨fun j hj => by simp [Coeff.invertOffZero,h j hj],gap ω i*r,
    mul_le_mul_of_nonneg_left hr (gap_nonneg _ _),?_⟩
  simp only [Coeff.invertOffZero,Coeff.diagonal_apply,if_neg hi,e,divisor_real,gap,
    Complex.ofReal_mul,Complex.ofReal_inv,inv_neg]
  ring

theorem Slope.invert (ω : ℝ) {F : Family} {a : Seq} (h : Slope F a) :
    Slope (fun t => Coeff.invertOffZero (divisor ω) (F t))
      (Coeff.invertOffZero (divisor ω) a) := by
  obtain ⟨s,hf,ha⟩ := h.finite
  refine ⟨⟨s,fun t i hi => Coeff.diagonal_zero _ _ _ (hf t i hi),
    fun i hi => Coeff.diagonal_zero _ _ _ (ha i hi)⟩,?_⟩
  intro i
  exact (h.deriv i).const_mul (if i = 0 then 0 else (divisor ω i)⁻¹)

theorem Front.invert (ω : ℝ) {F : Family} {i r : ℤ} {Z : ℂ} {x y : ℝ}
    (h : Front r F i Z x y) (hi : i ≠ 0) (hj : i+r ≠ 0) :
    Front r (fun t => Coeff.invertOffZero (divisor ω) (F t)) i (-Z)
      (gap ω i*x) (gap ω (i+r)*y) := by
  obtain ⟨d,hd,h1,h2⟩ := h
  exact ⟨_,hd.invert ω,h1.invert ω hi,h2.invert ω hj⟩

end KAM.I.Jet
