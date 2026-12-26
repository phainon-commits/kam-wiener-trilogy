import KAM.III.RationalLabelSizeRange
import KAM.III.RationalFinalUnique

noncomputable section
namespace KAM.III
open Finset

theorem rational_near_label_size_upper {P U ν : ℕ} {T a w R : ℝ} {j : ℤ}
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ)) (hU₀ : (P:ℝ)^(0.5:ℝ) ≤ 2*U)
    (hU₁ : (U:ℝ) ≤ (P:ℝ)^(0.5:ℝ)) (hν : 0 < ν)
    (hT : T=(P:ℝ)^(0.5-a+w)) (hw : w ≤ a) (hR : 0 ≤ R)
    (hs : |Cells.shift P U ν j| ≤ R/P+R*((ν:ℝ)/U)*(P:ℝ)^(0.0484:ℝ)/T) :
    rationalLabelSize P U T (rationalLabel ν j) ≤ 2*R*(P:ℝ)^(0.0484:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  have hν₀ : 0 < (ν:ℝ) := Nat.cast_pos.mpr hν
  have hT₀ : 0 < T := by rw [hT]; positivity
  have H₀ : (U:ℝ)*T/P ≤ 1 := (rational_labelScale_bounds hp hU hU₀ hU₁ hT).2.trans
    (by rw [← Real.rpow_zero (P:ℝ)]; exact pow_order hP (by linarith))
  have H₁ : ((U:ℝ)*T/P)/(ν:ℝ) ≤ 1 := (div_le_iff₀ hν₀).2
    (by simpa only [one_mul] using H₀.trans (Nat.one_le_cast.mpr hν))
  have H := mul_le_mul_of_nonneg_left hs (show 0 ≤ (U:ℝ)*T/ν by positivity)
  have hQ := rational_displacement_exact (U:=(U:ℝ)) (T:=T) hp hU ν hν j
  rw [← rationalShift_cells] at hQ
  unfold rationalLabelSize
  rw [← hQ,show (U:ℝ)*|Cells.shift P U ν j|/ν*T= (U:ℝ)*T/ν*|Cells.shift P U ν j| by ring]
  refine H.trans ?_
  have H₂ : (U:ℝ)*T/ν*(R/P+R*((ν:ℝ)/U)*(P:ℝ)^(0.0484:ℝ)/T)=
      R*(((U:ℝ)*T/P)/(ν:ℝ))+R*(P:ℝ)^(0.0484:ℝ) := by
    field_simp [hp.ne',hU.ne',hν₀.ne',hT₀.ne']
    ring
  rw [H₂,two_mul]
  have hP₁ := Real.one_le_rpow hP (by norm_num : (0:ℝ)≤0.0484)
  have hFirst : R*(((U:ℝ)*T/P)/(ν:ℝ)) ≤ R*(P:ℝ)^(0.0484:ℝ) :=
    mul_le_mul_of_nonneg_left (H₁.trans hP₁) hR
  linarith only [hFirst]

end KAM.III
