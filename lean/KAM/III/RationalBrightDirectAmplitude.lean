import KAM.III.RationalBrightInitial

noncomputable section
namespace KAM.III
open KAM.I.Strip MeasureTheory Set

theorem rational_bright_direct_amplitude {U ν : ℕ} {P M CA T L s C E : ℝ}
    {A gd : ℝ → ℝ} {v Jd : Seq}
    (bright : Bright.Layer P U T (Flow.liftJet v 2) A M CA)
    {I : Cells.Arc U} (hI : I ∈ bright.arcs) (n : ℤ)
    (hP : 1 ≤ P) (hU : 0 < U) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hd : ∀ x, HasDerivAt (value Jd) (gd x) x)
    (hdc : Continuous gd) (hdB : ∀ x, |gd x| ≤ C)
    (hCost : (L/(U:ℝ))*(2*C) ≤ E*P^(0.011:ℝ)) :
    let g (z : ℝ) := physicalCorrection (0:Seq) L U (z/U) ((ν:ℝ)/U) s n+
      physicalCorrection Jd L U (z/U) ((ν:ℝ)/U) s n
    let a := Bright.normalizedWeight U A
    let F := rationalAmplitude (rationalWeightProduct a ((U:ℝ)*s)) g
    ∃ F', (∀ z, HasDerivAt F (F' z) z) ∧ Continuous F' ∧ (∀ z, ‖F z‖ ≤ 1) ∧
      (∫ z in (U:ℝ)*I.lo s..(U:ℝ)*I.hi s, ‖F' z‖) ≤
      2*CA+(‖mode 1‖*E)*P^(0.011:ℝ) := by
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
  have hfun : value (0:Seq)=(fun _ => (0:ℝ)) := by funext x; simp [value,eval]
  have hz x : HasDerivAt (value (0:Seq)) 0 x := by rw [hfun]; exact hasDerivAt_const x (0:ℝ)
  obtain ⟨F',hF,hFc,hFb,hVar⟩ :=
    rational_phase_product_data (U:=(U:ℝ)) (L:=L) (X:=(n:ℝ)/U) (τ:=(ν:ℝ)/U)
      (s:=s) (F:=0) hU₀ hL bright.normalized_deriv bright.normalized_deriv_cont
      (fun z => bright.regular.bound (z/U)) hz hd continuous_const hdc (by simp) hdB hlr
      (bright.clipped_product_variation hU hI s)
  refine ⟨F',?_,hFc,?_,hVar.trans ?_⟩
  · simpa only [physicalCorrection_eq_fast] using hF
  · simpa only [physicalCorrection_eq_fast] using hFb
  · rw [zero_add,mul_assoc (‖mode 1‖)]
    apply add_le_add le_rfl
    have h₀ : 0 ≤ ‖mode 1‖ * (E*P^(0.011:ℝ)) := by positivity
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCost (norm_nonneg _))
      (sub_nonneg.mpr hlr)).trans ?_
    exact (mul_le_of_le_one_left h₀ hlen).trans_eq (by ring)

end KAM.III
