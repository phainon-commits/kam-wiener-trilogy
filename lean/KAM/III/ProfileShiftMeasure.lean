import KAM.III.ProfileSmoothShift
import KAM.III.CellFolding

/-! Uniform L¹ cost of the two removed endpoint collars. -/
noncomputable section
namespace KAM.III.Profile
open Set MeasureTheory Finset

theorem integral_periodic_nat_scale (F : ℝ → ℂ) (hF : Cells.Field F)
    (hper : Function.Periodic F 1) {D : ℕ} (hD : 0 < D) :
    (∫ x in (0:ℝ)..1, F ((D:ℝ)*x))=∫ y in (0:ℝ)..1, F y := by
  have hD₀ : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [intervalIntegral.integral_comp_mul_left F hD₀,mul_zero,mul_one]
  have h := hper.intervalIntegral_add_zsmul_eq (D:ℤ) 0 (fun a b => hF.integrate a b)
  rw [zsmul_one,Int.cast_natCast,zero_add] at h
  rw [h,← Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast,smul_smul,inv_mul_cancel₀ hD₀,one_smul,zero_add]

def sawBad (ε x : ℝ) : ℝ := if Int.fract x ∈ Icc ε (1-ε) then 0 else 1

theorem sawBad_measurable (ε : ℝ) : Measurable (sawBad ε) := by
  have hfr : Measurable (Int.fract : ℝ → ℝ) := by
    intro U hU
    rw [Int.preimage_fract]
    exact MeasurableSet.iUnion (fun z : ℤ => measurable_id.sub_const _ (hU.inter measurableSet_Ico))
  unfold sawBad
  exact measurable_const.piecewise (hfr measurableSet_Icc) measurable_const

theorem sawBad_periodic (ε : ℝ) : Function.Periodic (sawBad ε) 1 := by
  intro x
  simp only [sawBad,Int.fract_add_one]

theorem sawBad_nonneg (ε x : ℝ) : 0 ≤ sawBad ε x := by
  unfold sawBad
  split <;> norm_num

theorem sawBad_le_one (ε x : ℝ) : sawBad ε x ≤ 1 := by
  unfold sawBad
  split <;> norm_num

theorem integral_sawBad {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    (∫ x in (0:ℝ)..1, sawBad ε x)=2*ε := by
  let S := Icc ε (1-ε)
  have hEq (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      sawBad ε x=1-S.indicator (fun _ => (1:ℝ)) x := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hh : Int.fract x ∈ S ↔ x ∈ S := by
      rcases hx.2.eq_or_lt with rfl|hl
      · have ha : Int.fract (1:ℝ)=0 := by simp [Int.fract]
        rw [ha]
        simp [S,show ¬ ε ≤ (0:ℝ) from not_le_of_gt hε,
          show ¬ (1:ℝ) ≤ 1-ε from by linarith]
      · rw [Int.fract_eq_self.mpr ⟨hx.1,hl⟩]
    unfold sawBad
    by_cases hm : x ∈ S
    · rw [if_pos (hh.mpr hm),indicator_of_mem hm,sub_self]
    · rw [if_neg (fun hy => hm (hh.mp hy)),indicator_of_notMem hm,sub_zero]
  rw [intervalIntegral.integral_congr hEq]
  have hsi : IntervalIntegrable (S.indicator (fun _ => (1:ℝ))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_const : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 1)).indicator measurableSet_Icc
  rw [intervalIntegral.integral_sub intervalIntegrable_const hsi,intervalIntegral.integral_const,
    intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator measurableSet_Icc]
  have hsubset : S ⊆ Ioc (0:ℝ) 1 := fun _ hx => ⟨hε.trans_le hx.1,by linarith [hx.2]⟩
  rw [Set.inter_eq_self_of_subset_right hsubset]
  change (1-0:ℝ) • (1:ℝ) - (∫ _ in Icc ε (1-ε), (1:ℝ)) = _
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith)]
  simp only [smul_eq_mul,mul_one,sub_zero]
  linarith

theorem integral_sawBad_scaled {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/2)
    {D : ℕ} (hD : 0 < D) :
    (∫ x in (0:ℝ)..1, sawBad ε ((D:ℝ)*x))=2*ε := by
  let F (x : ℝ) : ℂ := sawBad ε x
  have hF : Cells.Field F := ⟨Complex.continuous_ofReal.measurable.comp (sawBad_measurable ε),
    ⟨1,fun x => by
      rw [show F x = (sawBad ε x:ℂ) by rfl,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sawBad_nonneg ε x)]
      exact sawBad_le_one ε x⟩⟩
  have hper : Function.Periodic F 1 := fun x => congrArg Complex.ofReal (sawBad_periodic ε x)
  have h := integral_periodic_nat_scale F hF hper hD
  apply Complex.ofReal_injective
  dsimp [F] at h
  rw [intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal] at h
  rw [← integral_sawBad hε hε₁]
  exact h

end KAM.III.Profile
