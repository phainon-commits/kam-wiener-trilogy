import KAM.III.ProfileDualMax

/-! The weighted integral estimate underlying the upper certificate. -/
noncomputable section
namespace KAM.III.Profile.Certificate
open KAM.I.Strip MeasureTheory Set

theorem weighted_integral_bound (q f : ℝ → ℝ) (hq : Continuous q) (hf : Continuous f)
    (hpos : ∀ x, 0 < q x) :
    (∫ x in (0:ℝ)..1, f x)^2 ≤ (∫ x in (0:ℝ)..1, q x*(f x)^2)
      *(∫ x in (0:ℝ)..1, (q x)⁻¹) := by
  let A := ∫ x in (0:ℝ)..1, f x
  let B := ∫ x in (0:ℝ)..1, q x*(f x)^2
  let D := ∫ x in (0:ℝ)..1, (q x)⁻¹
  have hqc : Continuous (fun x => (q x)⁻¹) := hq.inv₀ (fun x => (hpos x).ne')
  have hD : 0 < D := by
    obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
      (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) hqc.continuousOn
    have hi := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
      (continuous_const.intervalIntegrable _ _) (hqc.intervalIntegrable _ _)
      (fun y hy => hmin hy)
    have hi' : (q x)⁻¹ ≤ D := by simpa [D,intervalIntegral.integral_const] using hi
    exact (inv_pos.mpr (hpos x)).trans_le hi'
  let c := A/D
  have hf' (x : ℝ) : 0 ≤ q x*(f x)^2-(2*c)*f x+c^2*(q x)⁻¹ := by
    have hq' : q x ≠ 0 := (hpos x).ne'
    have he : q x*(f x)^2-(2*c)*f x+c^2*(q x)⁻¹ = (q x)*(f x-c/(q x))^2 := by
      field_simp [hq']
      ring
    rw [he]
    exact mul_nonneg (hpos x).le (sq_nonneg _)
  have hi := intervalIntegral.integral_nonneg (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one (fun x _ => hf' x)
  rw [intervalIntegral.integral_add (f:=fun x => q x*(f x)^2-(2*c)*f x) (g:=fun x => c^2*(q x)⁻¹)
    (((hq.mul (hf.pow 2)).sub (hf.const_mul (2*c))).intervalIntegrable _ _)
    ((hqc.const_mul (c^2)).intervalIntegrable _ _)] at hi
  rw [intervalIntegral.integral_sub (f:=fun x => q x*(f x)^2) (g:=fun x => (2*c)*f x) ((hq.mul (hf.pow 2)).intervalIntegrable _ _)
    ((hf.const_mul (2*c)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  change 0 ≤ B-2*c*A+c^2*D at hi
  have he : (B-2*c*A+c^2*D)*D = B*D-A^2 := by
    unfold c
    field_simp [hD.ne']
    ring
  exact sub_nonneg.mp (he ▸ mul_nonneg hi hD.le)

theorem upper_by_weighted_integrals (q : ℝ → ℝ) (hq : Continuous q)
    (hpos : ∀ x, 0 < q x) {U V : ℝ} (hU : 0 ≤ U)
    (hqV : (∫ x in (0:ℝ)..1, (q x)⁻¹) ≤ V)
    (hH : ∀ u : Seq, (∀ j, ‖u j‖ = w j) →
      (∫ x in (0:ℝ)..1, q x*‖eval u x‖^2) ≤ U) :
    K^2 ≤ U*V := by
  obtain ⟨u,hu,hK⟩ := dual_maximum
  have hcu := (dual_mem (fun j => (hu j).le)).continuous_eval le_rfl
  have hh := weighted_integral_bound q (fun x => ‖eval u x‖) hq hcu.norm hpos
  have hv : 0 ≤ ∫ x in (0:ℝ)..1, (q x)⁻¹ := intervalIntegral.integral_nonneg
    zero_le_one (fun x _ => (inv_pos.mpr (hpos x)).le)
  rw [hK]
  exact hh.trans (mul_le_mul (hH u hu) hqV hv hU)

end KAM.III.Profile.Certificate



