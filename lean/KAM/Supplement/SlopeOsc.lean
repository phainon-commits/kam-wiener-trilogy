import KAM.Supplement.SlopeShield

/-! Integration by parts with an imaginary shift in the denominator.
This argument only uses a uniform approximation to the first derivative. -/
noncomputable section
namespace KAM.Supplement
open KAM.I.Strip MeasureTheory Real
open scoped Polynomial

def oscError (m L : ℕ) (R δ τ η : ℝ) :=
  logLoss m η + τ / η + δ / τ + 2 * π * (L / R) / τ ^ 2

namespace SparseSlope
variable {m L : ℕ} {p : KAM.I.Strip.Seq}

lemma point_error {a b y u v : ℂ} {R δ τ M : ℝ}
    (hR : 0 < R) (ht : 0 < τ) (he : u = y + Complex.I * τ)
    (ha : ‖a‖ = 1) (hu : τ ≤ ‖u‖) (hv : ‖v‖ ≤ M)
    (hb : ‖b - Complex.I * R * y * a‖ ≤ R * δ) :
    ‖Complex.I * R * a - (b * u - a * v) / u ^ 2‖ ≤
      R * (τ / ‖u‖) + R * δ / τ + M / τ ^ 2 := by
  have hup := ht.trans_le hu
  have hu0 := norm_pos_iff.mp hup
  have hh : Complex.I * R * a - (b * u - a * v) / u ^ 2 =
      Complex.I * R * a * (Complex.I * τ) / u -
      (b - Complex.I * R * y * a) / u + a * v / u ^ 2 := by
    field_simp
    rw [he]
    ring
  rw [hh]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, ha,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht, abs_of_pos hR, one_mul, one_mul, mul_one, mul_div_assoc]
  · rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans hb) hb ht hu
  · rw [norm_div, norm_mul, ha, one_mul, norm_pow]
    exact div_le_div₀ ((norm_nonneg _).trans hv) hv (by positivity) (pow_le_pow_left₀ ht.le hu _)

theorem oscillation (h : SparseSlope m L p) (ξ : ℝ)
    {F F' : ℝ → ℂ} (hf : ∀ x : ℝ, HasDerivAt F (F' x) x) (hc : Continuous F')
    (hp : F 1 = F 0) (hone : ∀ x, ‖F x‖ = 1)
    {R δ τ η : ℝ} (hR : 0 < R) (ht : 0 < τ) (hη : 0 < η) (hu : η < 1)
    (ha : ∀ x : ℝ, ‖F' x - Complex.I * R * (eval p x - (ξ:ℂ)) * F x‖ ≤ R * δ) :
    ‖∫ x in (0:ℝ)..1, F x‖ ≤ oscError m L R δ τ η := by
  let u := shield p ξ τ
  let v (x : ℝ) := eval (D p) x
  let r (x : ℝ) := (F' x * u x - F x * v x) / u x ^ 2
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hn : ∀ x, u x ≠ 0 := h.shield_ne ξ ht
  have hc' : Continuous u := h.shield_cont ξ τ
  have hr : Continuous r := ((hc.mul hc').sub
    (hF.mul (h.memD.continuous_eval le_rfl))).div (hc'.pow 2) (fun x => pow_ne_zero _ (hn x))
  have hp' : u 1 = u 0 := by
    have e := eval_periodic p 0
    rw [zero_add] at e
    simp only [u, shield, Complex.ofReal_one, Complex.ofReal_zero, e]
  have hz : (∫ x in (0:ℝ)..1, r x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F / u)
      (fun x _ => (hf x).div (h.shield_deriv ξ τ x) (hn x)) (hr.intervalIntegrable _ _)]
    simp only [Pi.div_apply, hp, hp', sub_self]
  have hi : Continuous (fun x => τ / ‖u x‖) :=
    continuous_const.div hc'.norm (fun x => norm_ne_zero_iff.mpr (hn x))
  have hab : ‖∫ x in (0:ℝ)..1, Complex.I * R * F x - r x‖ ≤
      ∫ x in (0:ℝ)..1, R * (τ / ‖u x‖) + R * δ / τ + 2 * π * L / τ ^ 2 := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · exact Filter.Eventually.of_forall fun x _ => point_error hR ht rfl (hone x)
        (h.shield_below ξ τ x).1 (h.deriv_bound x) (ha x)
    · exact (((continuous_const.mul hi).add continuous_const).add continuous_const).intervalIntegrable _ _
  have hj : Continuous (fun x => Complex.I * (R:ℂ) * F x) := continuous_const.mul hF
  have hj₁ : Continuous (fun x => R * (τ / ‖u x‖)) := continuous_const.mul hi
  have hj₂ : Continuous (fun x => R * (τ / ‖u x‖) + R * δ / τ) := hj₁.add continuous_const
  rw [intervalIntegral.integral_sub (hj.intervalIntegrable _ _)
        (hr.intervalIntegrable _ _), hz, sub_zero, intervalIntegral.integral_const_mul,
      norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, one_mul,
      intervalIntegral.integral_add (hj₂.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_add (hj₁.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_const, sub_zero, one_smul, one_smul] at hab
  apply le_of_mul_le_mul_left _ hR
  refine hab.trans ?_
  have hb := mul_le_mul_of_nonneg_left (h.shield_average ξ ht hη hu) hR.le
  unfold oscError
  calc
    _ ≤ R * (logLoss m η + τ / η) + R * δ / τ + 2 * π * L / τ ^ 2 := add_le_add_left (add_le_add_left hb _) _
    _ = _ := by field_simp

end SparseSlope
end KAM.Supplement
