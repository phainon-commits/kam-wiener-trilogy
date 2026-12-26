import KAM.III.VariationAnalytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The scalar function in the exact fine mask, before division by eta.
The cutoff is already zero beyond the clipped range by monotonicity of
the exponential, even if the original logarithmic curvature is large. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip
open Set

def expChord (δ z : ℝ) : ℝ := (Real.exp (δ*z)-1)/δ

def fineMask (χ A : ℝ → ℝ) (c δ η x z : ℝ) : ℝ :=
  χ (c*A x*expChord δ z/η)

private theorem expChord_hasDeriv {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    HasDerivAt (expChord δ) (Real.exp (δ*z)) z := by
  have ht := ((((hasDerivAt_id z).const_mul δ).exp).sub_const 1).div_const δ
  simpa [expChord,hδ.ne',mul_comm] using! ht

private theorem expChord_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (expChord δ) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hδ.le)) 1) hδ.le

private theorem expChord_lip {δ M : ℝ} (hδ : 0 < δ) (hM : δ*M ≤ 1)
    {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |expChord δ x-expChord δ y| ≤ Real.exp 1*|x-y| := by
  have hd (t : ℝ) (_ : t ∈ Icc (-M) M) :
      HasDerivWithinAt (expChord δ) (Real.exp (δ*t)) (Icc (-M) M) t :=
    (expChord_hasDeriv hδ t).hasDerivWithinAt
  have hd' (t : ℝ) (ht : t ∈ Icc (-M) M) : ‖Real.exp (δ*t)‖ ≤ Real.exp 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left ht.2 hδ.le).trans hM
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le hd hd'
      (abs_le.mp hy) (abs_le.mp hx)

private theorem expChord_half {δ x : ℝ} (hδ : 0 < δ) (hx : δ*|x| ≤ 1/2) :
    |expChord δ x-x| ≤ |x|/2 := by
  have hdz : |δ*x| ≤ 1 := by rw [abs_mul,abs_of_pos hδ]; linarith
  have ht := Real.norm_exp_sub_one_sub_id_le (x := δ*x) (by simpa [Real.norm_eq_abs] using hdz)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos hδ] at ht
  unfold expChord
  rw [show (Real.exp (δ*x)-1)/δ-x = (Real.exp (δ*x)-1-δ*x)/δ by field_simp,
    abs_div,abs_of_pos hδ]
  apply (div_le_iff₀ hδ).mpr
  exact ht.trans (by nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ δ*|x| by positivity)])

theorem fineMask_zero {χ A : ℝ → ℝ} {c δ η T E a b : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hη : 0 < η) (hE : 0 ≤ E)
    (hA : ∀ x ∈ Icc a b, 1/2 ≤ A x) (hmin : 8*η ≤ c*(T-E))
    (hmax : δ*(T+E) ≤ 1/2) (hχ : ∀ z, 2 ≤ |z| → χ z = 0)
    (x : ℝ) (hx : x ∈ Icc a b) (z : ℝ) (hz : T-E ≤ |z|) :
    fineMask χ A c δ η x z = 0 := by
  have hQ : 0 < T-E := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hn]
  have hax := hA x hx
  have hca : 0 < c*A x := mul_pos hc (by linarith)
  have ht : δ*(T-E) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by linarith : T-E ≤ T+E) hδ.le).trans hmax
  unfold fineMask
  apply hχ
  rcases le_or_gt 0 z with hz0|hz0
  · rw [abs_of_nonneg hz0] at hz
    have hnear := expChord_half (x := T-E) hδ (by rwa [abs_of_pos hQ])
    have hbase : (T-E)/2 ≤ expChord δ z := by
      have hm := expChord_mono hδ hz
      rw [abs_of_pos hQ] at hnear
      linarith [(abs_le.mp hnear).1]
    have hbound := mul_le_mul_of_nonneg_left hbase hca.le
    have hlow := mul_le_mul_of_nonneg_right hax (show 0 ≤ c*(T-E) by positivity)
    have h : 2 ≤ c*A x*expChord δ z/η := (le_div_iff₀ hη).2 (by nlinarith)
    exact h.trans (le_abs_self _)
  · rw [abs_of_neg hz0] at hz
    have hnear := expChord_half (x := -(T-E)) hδ (by rw [abs_neg,abs_of_pos hQ]; exact ht)
    have hbase : expChord δ z ≤ -(T-E)/2 := by
      have hm := expChord_mono hδ (by linarith : z ≤ -(T-E))
      rw [abs_neg,abs_of_pos hQ] at hnear
      linarith [(abs_le.mp hnear).2]
    have hbound := mul_le_mul_of_nonneg_left hbase hca.le
    have hlow := mul_le_mul_of_nonneg_right hax (show 0 ≤ c*(T-E) by positivity)
    have h : c*A x*expChord δ z/η ≤ -2 := (div_le_iff₀ hη).2 (by nlinarith)
    exact (by linarith : 2 ≤ -(c*A x*expChord δ z/η)).trans (neg_le_abs _)

theorem fineMask_lip {χ A : ℝ → ℝ} {c δ η M A₀ K L a b : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hη : 0 < η) (hM : 0 ≤ M) (hδM : δ*M ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hA : ∀ x ∈ Icc a b, |A x| ≤ A₀)
    (hLipA : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |A x-A y| ≤ L*|x-y|)
    (hLipχ : ∀ x y, |χ x-χ y| ≤ K*|x-y|)
    (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b)
    (v z : ℝ) (hv : |v| ≤ M) (hz : |z| ≤ M) :
    |fineMask χ A c δ η x v-fineMask χ A c δ η y z| ≤
      (K*c/η*L*Real.exp 1*M)*|x-y|+(K*c/η*A₀*Real.exp 1)*|v-z| := by
  have he := expChord_lip hδ hδM hv hz
  have hem : |expChord δ v| ≤ Real.exp 1*M := by
    have h := expChord_lip hδ hδM hv (by simpa using hM : |(0:ℝ)| ≤ M)
    have he : expChord δ 0 = 0 := by simp [expChord]
    rw [he,sub_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
  have h := hLipχ (c*A x*expChord δ v/η) (c*A y*expChord δ z/η)
  unfold fineMask
  refine h.trans ?_
  rw [show c*A x*expChord δ v/η-c*A y*expChord δ z/η =
    (c/η)*((A x-A y)*expChord δ v+A y*(expChord δ v-expChord δ z)) by ring,
    abs_mul, abs_of_pos (div_pos hc hη)]
  have hA0 := (abs_nonneg _).trans (hA y hy)
  have hh : |(A x-A y)*expChord δ v+A y*(expChord δ v-expChord δ z)| ≤
      L*|x-y| *(Real.exp 1*M) + A₀*(Real.exp 1*|v-z|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (hLipA x hx y hy) hem (abs_nonneg _) (by positivity))
      (mul_le_mul (hA y hy) he (abs_nonneg _) hA0)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) hK).trans_eq (by ring)

end KAM.III




