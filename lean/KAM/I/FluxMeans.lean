import KAM.I.FluxReal

/-! Mean obstructions for the two real cohomological equations. -/
namespace KAM.I.Flux

theorem compatible_of_mean_zero {h a F : ℝ → ℝ}
    (dh : ∀ x, HasDerivAt h (a x) x) (ha : Continuous a)
    (hd : ∀ x, h (x+1) = h x + 1)
    (hF : Continuous F) (hp : Function.Periodic F 1)
    (hm : (∫ x in (0:ℝ)..1, F x) = 0) (ω : ℝ) :
    (∫ x in (0:ℝ)..1, a x * defect ω F h x) = 0 := by
  let V := fun t => ∫ x in (0:ℝ)..t, F x
  have dV : ∀ x, HasDerivAt V (F x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  have hV : Function.Periodic V 1 := by
    intro t
    have ht := mean_shift hF hp t
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1:ℝ), hm] at ht
    unfold V
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 t)
      (hF.intervalIntegrable t (t+1)), ht, add_zero]
  exact compatible dh ha hd dV hF hV ω

/-- For the second inversion take A(x)=h′(x)h′(x+ω).
Positivity, rather than a postulated nonzero integral, suffices on the real line. -/
theorem correct_mean {A z : ℝ → ℝ} (hc : Continuous A) (hp : ∀ x, 0 < A x)
    (hz : Continuous z) :
    let c := -(∫ x in (0:ℝ)..1, z x / A x) / (∫ x in (0:ℝ)..1, (A x)⁻¹)
    (∫ x in (0:ℝ)..1, (z x + c) / A x) = 0 := by
  intro c
  have hi : Continuous (fun x => (A x)⁻¹) := hc.inv₀ fun x => (hp x).ne'
  have h₀ : 0 < (∫ x in (0:ℝ)..1, (A x)⁻¹) :=
    intervalIntegral.intervalIntegral_pos_of_pos (hi.intervalIntegrable _ _)
      (fun x => inv_pos.mpr (hp x)) zero_lt_one
  have h₁ : Continuous (fun x => z x / A x) := hz.div hc (fun x => (hp x).ne')
  have h₂ : Continuous (fun x => c * (A x)⁻¹) := continuous_const.mul hi
  have hf : (fun x => (z x + c) / A x) = fun x => z x / A x + c * (A x)⁻¹ := by
    funext x
    rw [add_div, div_eq_mul_inv c]
  rw [hf, intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  unfold c
  rw [div_mul_cancel₀ _ h₀.ne', add_neg_cancel]

end KAM.I.Flux
