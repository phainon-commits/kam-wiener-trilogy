import KAM.III.RationalAmplitude
import KAM.III.RationalScaledClip

noncomputable section
namespace KAM.III
open Set MeasureTheory

theorem rational_integral_restrict_nonneg {f : ℝ → ℝ} {a b l r : ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) (ha : a ≤ l) (_hlr : l ≤ r) (hb : r ≤ b) :
    (∫ z in l..r, f z) ≤ ∫ z in a..b, f z := by
  have h₁ := intervalIntegral.integral_nonneg (μ := volume) ha (fun x _ => hf₀ x)
  have h₂ := intervalIntegral.integral_nonneg (μ := volume) hb (fun x _ => hf₀ x)
  have H₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) a l) (hf.intervalIntegrable l r)
  have H₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) a r) (hf.intervalIntegrable r b)
  linarith only [h₁,h₂,H₁,H₂]

def rationalWeightProduct (a : ℝ → ℝ) (S : ℝ) (z : ℝ) := a (z+S)*a z

def rationalWeightProductDeriv (a a' : ℝ → ℝ) (S : ℝ) (z : ℝ) :=
  a' (z+S)*a z+a (z+S)*a' z

theorem rationalWeightProduct_hasDeriv {a a' : ℝ → ℝ}
    (ha : ∀ z, HasDerivAt a (a' z) z) (S z : ℝ) :
    HasDerivAt (rationalWeightProduct a S) (rationalWeightProductDeriv a a' S z) z := by
  have H := (((ha (z+S)).comp z ((hasDerivAt_id z).add_const S)).mul (ha z))
  change HasDerivAt (fun x => a (x+S)*a x) (a' (z+S)*a z+a (z+S)*a' z) z
  simpa only [id,mul_one,Function.comp_def,Pi.mul_def] using H

theorem rationalWeightProduct_variation {a a' : ℝ → ℝ} {a₀ b₀ l r S V : ℝ}
    (hac : Continuous a) (ha : ∀ z, |a z| ≤ 1) (ha' : Continuous a')
    (hlr : l ≤ r) (h₁ : a₀ ≤ l) (h₂ : r ≤ b₀)
    (h₃ : a₀ ≤ l+S) (h₄ : r+S ≤ b₀)
    (hV : (∫ z in a₀..b₀, |a' z|) ≤ V) :
    (∫ z in l..r, |rationalWeightProductDeriv a a' S z|) ≤ 2*V := by
  have hn (z : ℝ) : |rationalWeightProductDeriv a a' S z| ≤ |a' (z+S)|+|a' z| := by
    unfold rationalWeightProductDeriv
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (ha _))
      (mul_le_of_le_one_left (abs_nonneg _) (ha _))
  have h' : IntervalIntegrable (fun z => |a' (z+S)|) volume l r :=
    (ha'.comp (continuous_id.add_const S)).abs.intervalIntegrable _ _
  have h₀ : IntervalIntegrable (fun z => |a' z|) volume l r :=
    ha'.abs.intervalIntegrable _ _
  have hA : (∫ z in l..r, |a' (z+S)|) ≤ V := by
    rw [intervalIntegral.integral_comp_add_right (fun y => |a' y|)]
    exact (rational_integral_restrict_nonneg ha'.abs (fun _ => abs_nonneg _)
      h₃ (add_le_add_left hlr S) h₄).trans hV
  have hB := (rational_integral_restrict_nonneg ha'.abs (fun _ => abs_nonneg _) h₁ hlr h₂).trans hV
  have hI : IntervalIntegrable (fun z => |rationalWeightProductDeriv a a' S z|) volume l r :=
    (show Continuous (fun z => |rationalWeightProductDeriv a a' S z|) from
      (((ha'.comp (continuous_id.add_const S)).mul hac).add
        ((hac.comp (continuous_id.add_const S)).mul ha')).abs).intervalIntegrable _ _
  exact (intervalIntegral.integral_mono_on hlr hI (h'.add h₀) (fun z _ => hn z)).trans (by
    rw [intervalIntegral.integral_add h' h₀]
    linarith only [hA,hB])

end KAM.III
