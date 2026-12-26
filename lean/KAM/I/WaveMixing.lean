import KAM.I.WaveDouble

/-! The term that changes indices between the two inversions carries an
extra factor ν⁻¹. The scalar compatibility correction has the same gain. -/
noncomputable section
namespace KAM.I.Strip

variable {ω A ν L d ρ C B : ℝ} {u b z g : Seq}

theorem adjustment_error (hp : 0 ≤ ρ) (hb : Mem ρ b) (hb' : size ρ b ≤ 2)
    (hn : 1/2 ≤ ‖b 0‖) (hz : Mem ρ z) (hz₀ : z 0 = 0) :
    Mem ρ (adjusted b z-z) ∧ size ρ (adjusted b z-z) ≤
      5 * size ρ (b-unit) * size ρ z := by
  let v := conv (b-unit) z
  have he : v = conv b z - z := by
    rw [show v = conv (b-unit) z by rfl,hb.sub_conv (unit_mem _) hz hp,unit,unit_conv]
  obtain ⟨hm,hv⟩ := (hb.sub (unit_mem _)).1.product hz hp
  have h₀ : ‖conv b z 0‖ ≤ size ρ v := by
    have hh : ‖v 0‖ ≤ size ρ v := hm.mean_bound
    rw [show v 0 = conv b z 0 by rw [he,Pi.sub_apply,hz₀,sub_zero]] at hh
    exact hh
  let a := -(conv b z) 0 / b 0
  have ha : ‖a‖ ≤ 2 * size ρ v := by
    rw [show a = _ by rfl,norm_div,norm_neg,div_le_iff₀ (by linarith : 0 < ‖b 0‖)]
    have hh := mul_le_mul_of_nonneg_left hn (size_nonneg ρ v)
    linarith
  obtain ⟨hs,he'⟩ := hb.scale a
  have he'' : adjusted b z-z = v + a • b := by rw [adjusted,he,add_sub_right_comm]
  rw [he'']
  obtain ⟨hw,hw'⟩ := hm.add hs
  have hh := mul_le_mul ha hb' (size_nonneg _ _) ((norm_nonneg _).trans ha)
  rw [he'] at hw'
  change size ρ v ≤ _ at hv
  change _ ≤ size ρ v + _ at hw'
  refine ⟨hw,hw'.trans ?_⟩
  linarith

def mixCost (A d B C : ℝ) := (1+30*B) * (waveCost A d)^2 * C

namespace Band
variable (h : Band ω A ν L d)
include h

theorem mixed (hr : 0 ≤ ρ-d/L) (hb : Mem ρ b) (hb' : size ρ b ≤ 2)
    (hn : 1/2 ≤ ‖b 0‖) (hc : size ρ (b-unit) ≤ 6 * (B/ν))
    (hz : Mem (ρ-d/L) z) (hz₀ : z 0 = 0)
    (hz₁ : size (ρ-d/L) z ≤ waveCost A d * C * Z ω A ν L)
    (hm : Mem (ρ-d/L-d/L) (solvePlus ω z))
    (hs : size (ρ-d/L-d/L) (solvePlus ω z) ≤ (waveCost A d)^2 * C * (Z ω A ν L)^2) :
    Mem (ρ-d/L-d/L) (solvePlus ω (adjusted b z)) ∧
    size (ρ-d/L-d/L) (solvePlus ω (adjusted b z)) ≤ mixCost A d B C * (Z ω A ν L)^2 := by
  have hr' : ρ-d/L ≤ ρ := sub_le_self _ h.shift.le
  obtain ⟨hm',hh'⟩ := hb.restrict hr'
  obtain ⟨hf,hh⟩ := adjustment_error hr hm' (hh'.trans hb') hn hz hz₀
  have he := (((hb.sub (unit_mem _)).1.restrict hr').2).trans hc
  have hx : size (ρ-d/L) (adjusted b z-z) ≤ 30 * B * (waveCost A d * C * Z ω A ν L) / ν := by
    have hv := h.pos
    refine hh.trans ?_
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 5))
      hz₁ (size_nonneg _ _) (mul_nonneg (by norm_num) ((size_nonneg _ _).trans he))
    exact hmul.trans_eq (by ring)
  obtain ⟨hg,hg'⟩ := h.arbitrary hf false
  have hstep : solvePlus ω (adjusted b z) =
      solvePlus ω z + inverse false ω (adjusted b z-z) := by
    simp only [inverse,Bool.false_eq_true,if_false,solvePlus,map_sub,add_sub_cancel]
  rw [hstep]
  obtain ⟨hu,hu'⟩ := hm.add hg
  have hq := h.price_pos
  have hv := h.pos
  have hZ := h.big
  refine ⟨hu,hu'.trans ((add_le_add hs hg').trans ?_)⟩
  have hk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hv.le) hq.le) hZ.le
  refine (add_le_add le_rfl hk).trans_eq ?_
  rw [mul_div_cancel₀ _ hv.ne',mixCost]
  ring

end Band
end KAM.I.Strip
