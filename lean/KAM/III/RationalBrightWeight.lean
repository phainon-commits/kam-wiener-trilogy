import KAM.III.BrightLayer
import KAM.III.CellFar
import KAM.III.RationalWeightProduct

noncomputable section
namespace KAM.III.Bright
open MeasureTheory Set

variable {P T M C : ℝ} {U : ℕ} {g A : ℝ → ℝ}

def normalizedWeight (U : ℕ) (A : ℝ → ℝ) (z : ℝ) := A (z/U)

def normalizedWeightDeriv (U : ℕ) (A : ℝ → ℝ) (z : ℝ) := deriv A (z/U)/U

theorem Layer.normalized_deriv (B : Layer P U T g A M C) (z : ℝ) :
    HasDerivAt (normalizedWeight U A) (normalizedWeightDeriv U A z) z := by
  have H := ((B.regular.smooth (z/(U:ℝ))).hasDerivAt.comp z ((hasDerivAt_id z).div_const (U:ℝ)))
  change HasDerivAt (fun x => A (x/(U:ℝ))) (deriv A (z/(U:ℝ))/(U:ℝ)) z
  simpa only [Function.comp_def,id,div_eq_mul_inv,one_mul] using H

theorem Layer.normalized_deriv_cont (B : Layer P U T g A M C) :
    Continuous (normalizedWeightDeriv U A) :=
  (B.regular.regular.comp (continuous_id.div_const _)).div_const _

theorem Layer.normalized_variation (B : Layer P U T g A M C) (hU : 0 < U)
    {I : Cells.Arc U} (hI : I ∈ B.arcs) :
    (∫ z in (U:ℝ)*I.left..(U:ℝ)*I.right, |normalizedWeightDeriv U A z|) ≤ C := by
  have hU₀ : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  simp only [normalizedWeightDeriv,abs_div,abs_of_pos hU₀,intervalIntegral.integral_div]
  have H := intervalIntegral.inv_smul_integral_comp_div
    (a := (U:ℝ)*I.left) (b := (U:ℝ)*I.right) (fun y => |deriv A y|) (U:ℝ)
  simp only [smul_eq_mul,mul_div_cancel_left₀ _ hU₀.ne',← div_eq_inv_mul] at H
  exact H.le.trans (B.variation I hI)

theorem Layer.normalized_weight_identity (_B : Layer P U T g A M C) (hU : 0 < U) :
    (fun x => normalizedWeight U A ((U:ℝ)*x))=A := by
  have hU₀ : (U:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU.ne'
  funext x
  simp only [normalizedWeight,mul_div_cancel_left₀ _ hU₀]

theorem Layer.clipped_product_variation (B : Layer P U T g A M C) (hU : 0 < U)
    {I : Cells.Arc U} (hI : I ∈ B.arcs) (s : ℝ) :
    let a := normalizedWeight U A
    let a' := normalizedWeightDeriv U A
    (∫ z in (U:ℝ)*I.lo s..(U:ℝ)*I.hi s,
      |rationalWeightProductDeriv a a' ((U:ℝ)*s) z|) ≤ 2*C := by
  let a := normalizedWeight U A
  let a' := normalizedWeightDeriv U A
  have hU₀ : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  by_cases h : I.lo s=I.hi s
  · simp only [h,intervalIntegral.integral_same]
    have H := B.normalized_variation hU hI
    have hn : 0 ≤ ∫ z in (U:ℝ)*I.left..(U:ℝ)*I.right, |a' z| :=
      intervalIntegral.integral_nonneg (mul_le_mul_of_nonneg_left I.order hU₀.le) (fun z _ => abs_nonneg _)
    exact mul_nonneg (by norm_num) (hn.trans H)
  have hlt := (I.lo_le_hi s).lt_of_ne h
  have hLo := I.mutual hlt ⟨le_rfl,hlt.le⟩
  have hHi := I.mutual hlt ⟨hlt.le,le_rfl⟩
  apply rationalWeightProduct_variation (B.regular.cont.comp (continuous_id.div_const _))
    (fun z => B.regular.bound (z/U)) B.normalized_deriv_cont
    (mul_le_mul_of_nonneg_left hlt.le hU₀.le)
    (mul_le_mul_of_nonneg_left hLo.1.1 hU₀.le)
    (mul_le_mul_of_nonneg_left hHi.1.2 hU₀.le)
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hLo.2.1 hU₀.le
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hHi.2.2 hU₀.le
  · exact B.normalized_variation hU hI

end KAM.III.Bright