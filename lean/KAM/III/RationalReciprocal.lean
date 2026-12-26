import KAM.III.SignedSecant
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace KAM.III
open Set Polynomial MeasureTheory intervalIntegral

def rationalReciprocal (χ : ℝ → ℝ) (η t : ℝ) := (1-χ (t/η))/t

def rationalReciprocalDerivative (χ χ' : ℝ → ℝ) (η t : ℝ) :=
  (-(χ' (t/η)/η)*t-(1-χ (t/η)))/(t^2)

theorem rationalReciprocal_hasDeriv {χ χ' : ℝ → ℝ} {η : ℝ}
    (hη : 0 < η) (hχ : ∀ t, HasDerivAt χ (χ' t) t)
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) (t : ℝ) :
    HasDerivAt (rationalReciprocal χ η) (rationalReciprocalDerivative χ χ' η t) t := by
  by_cases hz : t=0
  · subst t
    have he : rationalReciprocal χ η =ᶠ[nhds 0] (fun _ => 0) := by
      filter_upwards [Ioo_mem_nhds (by linarith : -η < 0) hη] with x hx
      have h : |x/η| ≤ 1 := by
        rw [abs_div,abs_of_pos hη,div_le_one hη]
        exact abs_le.mpr ⟨hx.1.le,hx.2.le⟩
      simp [rationalReciprocal,hOne _ h]
    have H := (hasDerivAt_const (x := (0:ℝ)) (c := (0:ℝ))).congr_of_eventuallyEq he
    simpa [rationalReciprocalDerivative] using H
  · have H := ((((hχ (t/η)).comp t ((hasDerivAt_id t).div_const η)).const_sub 1).div
      (hasDerivAt_id t) hz)
    unfold rationalReciprocal rationalReciprocalDerivative
    convert H using 1 <;> first
    | rfl
    | simp only [Function.comp_apply,id_eq,mul_one,one_mul,div_eq_mul_inv]

theorem rationalReciprocal_bound {χ : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hχ : ∀ t, |χ t| ≤ 1) (hOne : ∀ t, |t| ≤ 1 → χ t=1) (t : ℝ) :
    |rationalReciprocal χ η t| ≤ 2/η := by
  by_cases h : |t| ≤ η
  · have H : |t/η| ≤ 1 := by rwa [abs_div,abs_of_pos hη,div_le_one hη]
    simp only [rationalReciprocal,hOne _ H,sub_self,zero_div,abs_zero]
    positivity
  · rw [rationalReciprocal,abs_div]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hχ (t/η)]))
      (abs_nonneg _)).trans (div_le_div_of_nonneg_left (by norm_num) hη (le_of_not_ge h))

theorem rational_cutoff_const_deriv {χ χ' : ℝ → ℝ} (hχ : ∀ t, HasDerivAt χ (χ' t) t)
    {v : ℝ} {K : ℝ} (hZero : ∀ t, K ≤ |t| → χ t=0) (hv : K < |v|) :
    χ' v=0 := by
  have he : χ =ᶠ[nhds v] (fun _ => 0) := by
    have hO := isOpen_lt (continuous_const : Continuous (fun _ : ℝ => K)) continuous_abs
    filter_upwards [hO.mem_nhds hv] with t ht
    exact hZero t (le_of_lt (show K < |t| from ht))
  exact (hχ v).unique ((hasDerivAt_const (x := v) (c := (0:ℝ))).congr_of_eventuallyEq he)

theorem rationalReciprocal_derivative_bound {χ χ' : ℝ → ℝ} {η K : ℝ}
    (hη : 0 < η) (hK : 0 ≤ K) (hχ : ∀ t, HasDerivAt χ (χ' t) t)
    (hχB : ∀ t, |χ t| ≤ 1) (hχD : ∀ t, |χ' t| ≤ K)
    (hOne : ∀ t, |t| ≤ 1 → χ t=1) (hZero : ∀ t, 2 ≤ |t| → χ t=0)
    (t : ℝ) :
    |rationalReciprocalDerivative χ χ' η t| ≤ (10*K+10)/(η^2+t^2) := by
  have hden : 0 < η^2+t^2 := by positivity
  by_cases hsmall : |t| < η
  · have hn : ∀ x ∈ Ioo (-η) η, rationalReciprocal χ η x = 0 := by
      intro x hx
      have H : |x/η| ≤ 1 := by
        rw [abs_div,abs_of_pos hη,div_le_one hη]
        exact abs_le.mpr ⟨hx.1.le,hx.2.le⟩
      simp [rationalReciprocal,hOne _ H]
    have ht : t ∈ Ioo (-η) η := abs_lt.mp hsmall
    have he : rationalReciprocal χ η =ᶠ[nhds t] (fun _ => 0) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact hn x hx
    rw [(rationalReciprocal_hasDeriv hη hχ hOne t).unique
        ((hasDerivAt_const (x := t) (c := (0:ℝ))).congr_of_eventuallyEq he),abs_zero]
    positivity
  have ht : η ≤ |t| := le_of_not_gt hsmall
  have htp := hη.trans_le ht
  have ht₂ : 0 < t^2 := sq_pos_of_ne_zero (abs_pos.mp htp)
  have hquad : η^2+t^2 ≤ 2*t^2 := by nlinarith [pow_le_pow_left₀ hη.le ht 2,sq_abs t]
  by_cases hb : |t| ≤ 2*η
  · have hg : |χ' (t/η)/η| * |t| ≤ 2*K := by
      rw [abs_div,abs_of_pos hη]
      have H := div_le_div_of_nonneg_right (hχD (t/η)) hη.le
      exact (mul_le_mul H hb (abs_nonneg _) (div_nonneg hK hη.le)).trans_eq (by field_simp [hη.ne'])
    have hB : |1-χ (t/η)| ≤ 2 := by linarith [(abs_sub 1 (χ (t/η))),hχB (t/η)]
    calc
      _ ≤ (2*K+2)/t^2 := by
        unfold rationalReciprocalDerivative
        rw [abs_div,abs_of_pos ht₂]
        apply div_le_div_of_nonneg_right _ ht₂.le
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,abs_neg]
        exact add_le_add hg hB
      _ ≤ (4*K+4)/(η^2+t^2) := by
        apply (div_le_div_iff₀ ht₂ hden).2
        nlinarith only [mul_le_mul_of_nonneg_left hquad (show 0 ≤ 2*K+2 by linarith)]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hden.le
  · have hv : 2 < |t/η| := by
      rw [abs_div,abs_of_pos hη,lt_div_iff₀ hη]
      exact lt_of_not_ge hb
    have hd := rational_cutoff_const_deriv hχ hZero hv
    unfold rationalReciprocalDerivative
    rw [hd,hZero _ hv.le,zero_div,neg_zero,zero_mul,sub_zero,zero_sub,abs_div,abs_neg,
      abs_one,abs_of_pos ht₂]
    apply (div_le_div_iff₀ ht₂ hden).2
    nlinarith only [hquad,mul_nonneg hK ht₂.le]

theorem rational_arctan_primitive {η : ℝ} (hη : 0 < η) (t : ℝ) :
    HasDerivAt (fun x => Real.arctan (x/η)/η) (1/(η^2+t^2)) t := by
  have h := ((Real.hasDerivAt_arctan (t/η)).comp t ((hasDerivAt_id t).div_const η)).div_const η
  have he : 1/(1+(t/η)^2)*(1/η)/η=1/(η^2+t^2) := by
    have H : 0 < 1+(t/η)^2 := by positivity
    have HH : 0 < η^2+t^2 := by positivity
    field_simp [hη.ne',H.ne',HH.ne']
  simpa only [Function.comp_apply,id_eq,he] using h

end KAM.III
