import KAM.III.RationalArcKernel

noncomputable section
namespace KAM.III
open Classical
open KAM.I.Strip MeasureTheory Set

theorem rational_scale_overlap {U : ℕ} (I : Cells.Arc U) (s : ℝ)
    (hU : 0 < (U:ℝ)) (z : ℝ) :
    z/(U:ℝ) ∈ I.overlap s ↔ z ∈ Ioc ((U:ℝ)*I.lo s) ((U:ℝ)*I.hi s) := by
  rw [I.overlap_eq]
  simp only [mem_Ioc,lt_div_iff₀ hU,div_le_iff₀ hU,mul_comm (U:ℝ)]

theorem rational_scaled_clip {U : ℕ} (I : Cells.Arc U) (s : ℝ)
    (hU : 0 < (U:ℝ)) (F : ℝ → ℂ) :
    (∫ z in (0:ℝ)..1,
      if z/(U:ℝ) ∈ I.overlap s then ((U:ℝ):ℂ)⁻¹*F z else 0) =
      ((U:ℝ):ℂ)⁻¹ * (∫ z in (U:ℝ)*I.lo s..(U:ℝ)*I.hi s, F z) := by
  let E := Ioc ((U:ℝ)*I.lo s) ((U:ℝ)*I.hi s)
  have hEc : E ⊆ Ioc (0:ℝ) 1 := by
    intro z hz
    have H := (rational_scale_overlap I s hU z).2 hz
    refine ⟨?_,?_⟩
    · exact (div_pos_iff_of_pos_right hU).mp (I.start.trans_lt H.1.1)
    · have hR : I.right ≤ 1/(U:ℝ) := by simpa only [Cells.step,one_div] using I.last
      have h := (div_le_div_iff_of_pos_right hU).mp (H.1.2.trans hR)
      exact h
  rw [show (fun z : ℝ => if z/(U:ℝ)∈I.overlap s then ((U:ℝ):ℂ)⁻¹*F z else 0) =
    E.indicator (fun z => ((U:ℝ):ℂ)⁻¹*F z) from by
      funext z
      rw [rational_scale_overlap I s hU]
      rfl]
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr hEc,
    intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left (I.lo_le_hi s) hU.le)]

theorem rational_scaled_clip_norm {U : ℕ} (I : Cells.Arc U) (s : ℝ)
    (hU : 0 < (U:ℝ)) (F : ℝ → ℂ) :
    ‖∫ z in (0:ℝ)..1, if z/(U:ℝ)∈I.overlap s then ((U:ℝ):ℂ)⁻¹*F z else 0‖ =
      ‖∫ z in (U:ℝ)*I.lo s..(U:ℝ)*I.hi s, F z‖/(U:ℝ) := by
  rw [rational_scaled_clip I s hU,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hU,div_eq_mul_inv,mul_comm]

end KAM.III
