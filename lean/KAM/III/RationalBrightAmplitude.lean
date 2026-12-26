import KAM.III.RationalBrightWeight
import KAM.III.RationalPhaseProduct
import KAM.III.RationalPlanMask

noncomputable section
namespace KAM.III
open KAM.I.Strip MeasureTheory Set

theorem physicalCorrection_eq_fast (B : Seq) (L U z τ s : ℝ) (n : ℤ) :
    physicalCorrection B L U (z/U) τ s n=physicalFastCorrection B L U ((n:ℝ)/U) (τ+s) z := by
  unfold physicalCorrection physicalFastCorrection
  dsimp only
  rw [add_assoc ((n:ℝ)/U+z/U)]

theorem rational_bright_first_amplitude {U ν : ℕ} {P M CA T L s : ℝ}
    {A : ℝ → ℝ} {v Jt Jd : Seq} {gt gd : ℝ → ℝ}
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M CA)
    {I : Cells.Arc U} (hI : I ∈ bright.arcs) (n : ℤ)
    (hP : 1 ≤ P) (hU : 0 < U) (hU' : P^(0.5:ℝ) ≤ 2*U)
    (hL : 0 ≤ L) (hL' : L ≤ lStar P)
    (ht : ∀ x, HasDerivAt (value Jt) (gt x) x)
    (hd : ∀ x, HasDerivAt (value Jd) (gd x) x)
    (htc : Continuous gt) (hdc : Continuous gd)
    (htB : ∀ x, |gt x| ≤ P^(-(0.8:ℝ))) (hdB : ∀ x, |gd x| ≤ P^(-(0.8:ℝ))) :
    let g (z : ℝ) := physicalCorrection Jt L U (z/U) ((ν:ℝ)/U) s n+
      physicalCorrection Jd L U (z/U) ((ν:ℝ)/U) s n
    let a := Bright.normalizedWeight U A
    let F := rationalAmplitude (rationalWeightProduct a ((U:ℝ)*s)) g
    ∃ F', (∀ z, HasDerivAt F (F' z) z) ∧ Continuous F' ∧ (∀ z, ‖F z‖ ≤ 1) ∧
      (∫ z in (U:ℝ)*I.lo s..(U:ℝ)*I.hi s, ‖F' z‖) ≤
      2*CA+(8*‖mode 1‖)*P^(0.216:ℝ) := by
  let a := Bright.normalizedWeight U A
  let a' := Bright.normalizedWeightDeriv U A
  let l := (U:ℝ)*I.lo s
  let r := (U:ℝ)*I.hi s
  have hU₀ : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hlr : l ≤ r := mul_le_mul_of_nonneg_left (I.lo_le_hi s) hU₀.le
  have hlen : r-l ≤ 1 := by
    by_cases h : I.lo s=I.hi s
    · simp [r,l,h]
    have H := I.mutual ((I.lo_le_hi s).lt_of_ne h) ⟨I.lo_le_hi s,le_rfl⟩
    have hR := mul_le_mul_of_nonneg_left (H.1.2.trans I.last) hU₀.le
    have hl₀ : 0 ≤ l := mul_nonneg hU₀.le (I.start.trans (le_max_left _ _))
    change r ≤ (U:ℝ)*Cells.step U at hR
    rw [Cells.step,mul_inv_cancel₀ hU₀.ne'] at hR
    linarith
  obtain ⟨F',hF,hFc,hFb,hVar⟩ :=
    rational_phase_product_data (U:=(U:ℝ)) (L:=L) (X:=(n:ℝ)/U) (τ:=(ν:ℝ)/U)
      (s:=s) hU₀ hL bright.normalized_deriv bright.normalized_deriv_cont
      (fun z => bright.regular.bound (z/U)) ht hd htc hdc htB hdB hlr
      (bright.clipped_product_variation hU hI s)
  have hCost : (L/(U:ℝ))*(2*(P^(-(0.8:ℝ))+P^(-(0.8:ℝ)))) ≤ 8*P^(0.216:ℝ) := by
    have H := fast_trans_phase_deriv_budget hP hU₀ hU' hL hL'
    linarith only [H,show (L/(U:ℝ))*(2*(P^(-(0.8:ℝ))+P^(-(0.8:ℝ)))) =
      2*((L/(U:ℝ))*(2*P^(-(0.8:ℝ)))) by ring]
  refine ⟨F',?_,hFc,?_,hVar.trans ?_⟩
  · simpa only [physicalCorrection_eq_fast] using hF
  · simpa only [physicalCorrection_eq_fast] using hFb
  · refine add_le_add le_rfl ?_
    have hh : 0 ≤ ‖mode 1‖*((L/(U:ℝ))*(2*(P^(-(0.8:ℝ))+P^(-(0.8:ℝ))))) := by positivity
    exact (mul_le_of_le_one_left hh hlen).trans
      ((mul_le_mul_of_nonneg_left hCost (norm_nonneg _)).trans_eq (by ring))

end KAM.III
