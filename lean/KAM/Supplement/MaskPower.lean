import KAM.Supplement.JumpMain

/-! When the later pair dominates, the estimate is uniform even in the support restriction. -/
noncomputable section
namespace KAM.Supplement

open KAM.I KAM.II KAM.III KAM.III.Profile Filter Topology
open Wiener (X)

variable {ω : ℝ} {hw : Irrational ω} (h : WidePairs hw)

/-- One starting index works for every restriction admitting the zero observation. -/
theorem dominant_delay_bounds (hd : ∀ᶠ j in atTop, K ≤ h.delayRatio j)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ ok : X → Prop, ok 0 →
      errorsAtLeast ω (h.P j) (h.Q j) ok (h.delayRatio j-ε) ∧
      errorsAtMost ω (h.P j) (h.Q j) ok (h.delayRatio j+ε) := by
  have u := wide_inputs h
  have hwk : W < K := W_lt_Zd_one.trans_le (Zd_le_K _)
  filter_upwards [u.transfer hwk.le he, u.lower, u.delayed ε he,
    u.full (fun _ _ => True) (ε/4) (by positivity), hd] with j ht hl hd' hc hk
  intro ok ho
  have hu := ht ok ho (hc.filter (fun _ _ => trivial))
  rw [max_eq_right hk] at hu
  exact ⟨hl ok _ ho (hd' (hwk.trans_le hk) ok ho), hu⟩

private theorem relative_of_difference {f a : ℕ → ℝ} (ha : ∀ᶠ j in atTop, 1 ≤ a j)
    (hf : Tendsto (fun j => f j-a j) atTop (𝓝 0)) :
    Tendsto (fun j => f j/a j) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ha, Metric.tendsto_nhds.mp hf ε he] with j hj hh
  have hp := zero_lt_one.trans_le hj
  rw [Real.dist_eq, sub_zero] at hh
  rw [Real.dist_eq, div_sub_one hp.ne', abs_div, abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) hj).trans_lt hh

private theorem dominant_delay_convert (hd : ∀ᶠ j in atTop, K ≤ h.delayRatio j)
    (f : ℕ → ℝ)
    (hf : Tendsto (fun j => f j/scale (h.P j) (h.Q j)-h.delayRatio j) atTop (𝓝 0)) :
    Tendsto (fun j => f j/(h.delayRatio j*(h.P j:ℝ)^(-12953/2500:ℝ)))
      atTop (𝓝 (1/(4*Real.pi^2))) ∧
    Tendsto (fun j => f j/(rad (h.P j)*rho ω r (cut (h.P j)))) atTop (𝓝 1) := by
  have hwk : W ≤ K := (W_le_Zd 1).trans (Zd_le_K _)
  have ha : ∀ᶠ j in atTop, 1 ≤ h.delayRatio j :=
    hd.mono fun _ hj => (by norm_num : (1:ℝ) ≤ 6.85).trans (peak_lower.trans (hwk.trans hj))
  have hv := relative_of_difference ha hf
  constructor
  · have hp := hv.mul (physical_scale_to_power h)
    rw [one_mul] at hp
    refine hp.congr fun j => ?_
    have hp' : 0 < h.P j := WidePairs.den_pos hw _
    have hq' : 0 < h.Q j := WidePairs.den_pos hw _
    rw [div_right_comm, ← mul_div_assoc, div_mul_cancel₀ _ (scale_pos hp' hq').ne', div_div]
  · have hρ : Tendsto (fun j =>
        4*Real.pi^2*rho ω r (cut (h.P j))/(h.Q j:ℝ)^(2-r)-h.delayRatio j)
        atTop (𝓝 0) := by
      refine h.delayed_linear_comparison.congr' ?_
      filter_upwards [hd] with j hj
      rw [max_eq_right (hwk.trans hj)]
    have hr := hv.div (relative_of_difference ha hρ) one_ne_zero
    rw [div_one] at hr
    refine hr.congr' ?_
    filter_upwards [ha] with j hj
    have ha' : 0 < h.delayRatio j := zero_lt_one.trans_le hj
    let Q : ℝ := h.Q j
    let R := rho ω r (cut (h.P j))
    let t := rad (h.P j)
    have hq : 0 < Q := Nat.cast_pos.mpr (WidePairs.den_pos hw _)
    have ht : 0 < t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (WidePairs.den_pos hw _)) _
    change ((f j/(t*Q^(2-r)/(4*Real.pi^2)))/h.delayRatio j)/
      ((4*Real.pi^2*R/Q^(2-r))/h.delayRatio j) = f j/(t*R)
    by_cases hR : R = 0
    · simp [hR]
    · field_simp [Real.pi_ne_zero,hR,ht.ne',ha'.ne',(Real.rpow_pos_of_pos hq _).ne']

/-- The physical power is unchanged, with a varying leading coefficient.
The ratio to the linear benchmark tends to one for both losses. -/
theorem dominant_delay_physical (hd : ∀ᶠ j in atTop, K ≤ h.delayRatio j)
    (ok : ℕ → X → Prop) (ho : ∀ j, ok j 0) :
    asymptoticRisk ω h.P h.Q ok h.delayRatio ∧
    (Tendsto (fun j => actualJ ω r 0 (cut (h.P j)) (ok j) (rad (h.P j)) /
      (h.delayRatio j*(h.P j:ℝ)^(-12953/2500:ℝ))) atTop (𝓝 (1/(4*Real.pi^2))) ∧
    Tendsto (fun j => actualJ ω r 0 (cut (h.P j)) (ok j) (rad (h.P j)) /
      (rad (h.P j)*rho ω r (cut (h.P j)))) atTop (𝓝 1)) ∧
    (Tendsto (fun j => actualB ω r 0 (cut (h.P j)) (ok j) (rad (h.P j)) /
      (h.delayRatio j*(h.P j:ℝ)^(-12953/2500:ℝ))) atTop (𝓝 (1/(4*Real.pi^2))) ∧
    Tendsto (fun j => actualB ω r 0 (cut (h.P j)) (ok j) (rad (h.P j)) /
      (rad (h.P j)*rho ω r (cut (h.P j)))) atTop (𝓝 1)) := by
  have hs : asymptoticRisk ω h.P h.Q ok h.delayRatio := by
    apply limit_from_enclosures
    intro ε he
    exact (dominant_delay_bounds h hd he).mono fun j hj => hj _ (ho j)
  exact ⟨hs, dominant_delay_convert h hd _ hs.1, dominant_delay_convert h hd _ hs.2⟩

end KAM.Supplement
