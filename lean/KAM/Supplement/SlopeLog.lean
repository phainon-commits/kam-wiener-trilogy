import KAM.Supplement.SlopePolynomial

/-! The sublevel estimate allows a bounded test, including a soft cutoff. -/
noncomputable section
namespace KAM.Supplement
open KAM.I.Strip MeasureTheory Real
open scoped Polynomial

def logLoss (m : ℕ) (η : ℝ) : ℝ := (log (12 * m) + 2 * m * log 2) / log (3 / η)

namespace SparseSlope
variable {m D : ℕ} {p : KAM.I.Strip.Seq}

lemma mem (h : SparseSlope m D p) : Mem 0 p := by
  obtain ⟨S,_,hS⟩ := h.terms
  refine summable_of_ne_finset_zero (s := S) ?_
  intro i hi
  simp [not_not.mp (mt (hS i) hi), mass]

lemma valued (h : SparseSlope m D p) (x : ℝ) : ‖eval p x‖ ≤ 1 := by
  apply (h.mem.eval_bound (by simp : |(x:ℂ).im| ≤ (0:ℝ))).trans
  simpa [size,mass,weight] using h.upper

lemma ae_nonzero {q : ℂ[X]} (hq : q ≠ 0) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), q.eval (circleMap 0 1 (2 * π * x)) ≠ 0 := by
  rw [← restrict_Ioc_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioc, ae_iff]
  apply Set.Finite.measure_zero _ volume
  simp only [Classical.not_imp, not_not]
  have h := injOn_circleMap_of_abs_sub_le (c := 0) one_ne_zero
    (a := 0) (b := 2 * π) (by simp [abs_of_pos pi_pos])
  rw [Set.uIoc_of_le (by positivity : (0:ℝ) ≤ 2 * π)] at h
  have h2 : 0 < 2 * π := by positivity
  have hin : Set.InjOn (fun x => circleMap 0 1 (2 * π * x)) (Set.Ioc 0 1) := by
    intro x hx y hy e
    have r (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) : 2 * π * t ∈ Set.Ioc 0 (2 * π) :=
      ⟨mul_pos h2 ht.1,mul_le_of_le_one_right h2.le ht.2⟩
    exact mul_left_cancel₀ h2.ne' (h (r x hx) (r y hy) e)
  apply Set.Finite.of_finite_image (f := fun x => circleMap 0 1 (2 * π * x)) _
    (hin.mono (fun _ e => e.1))
  apply q.roots.finite_toSet.subset
  rintro _ ⟨x, ⟨_, h0⟩, rfl⟩
  exact (Polynomial.mem_roots hq).mpr h0

lemma logMean (h : SparseSlope m D p) (ξ : ℝ) :
    IntervalIntegrable (fun x : ℝ => log ‖eval p x - (ξ:ℂ)‖) volume 0 1 ∧
    (∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < ‖eval p x - (ξ:ℂ)‖) ∧
    log 3 - (∫ x in (0:ℝ)..1, log ‖eval p x - (ξ:ℂ)‖) ≤ log (12 * m) + 2 * m * log 2 := by
  obtain ⟨q,hq,hle,he⟩ := h.polynomial_witness ξ
  have hm := h.sizeable.1
  have hπ : 2 * π ≠ 0 := by positivity
  simp_rw [← he]
  refine ⟨?_,?_,?_⟩
  · simpa only [zero_div, div_self hπ] using
      (q.intervalIntegrable_mahlerMeasure.comp_mul_left (c := 2 * π))
  · filter_upwards [ae_nonzero hq] with _ hx
    exact norm_pos_iff.mpr hx
  · rw [intervalIntegral.integral_comp_mul_left
        (fun x => log ‖q.eval (circleMap 0 1 x)‖) hπ, mul_zero, mul_one, smul_eq_mul]
    have hq' := Polynomial.mahlerMeasure_pos_of_ne_zero hq
    have hh := Real.log_le_log zero_lt_one hle
    rw [log_one, log_mul (by positivity) hq'.ne', log_mul (by positivity) (by positivity),
      log_pow, Polynomial.mahlerMeasure_def_of_ne_zero hq, log_exp] at hh
    push_cast at hh
    rw [show 12 * (m:ℝ) = 3 * (4 * m) by ring, log_mul (by norm_num) (by positivity)]
    linarith

lemma logLoss_nonneg (h : SparseSlope m D p) {η : ℝ} (hη : 0 < η) (hu : η < 1) :
    0 ≤ logLoss m η := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.sizeable.1
  have hc : 1 < 3 / η := (one_lt_div hη).mpr (by linarith)
  exact div_nonneg (add_nonneg (log_nonneg (by linarith))
    (mul_nonneg (by positivity) (log_nonneg (by norm_num)))) (log_nonneg hc.le)

/-- The measurable test may take negative values. -/
theorem estimate (h : SparseSlope m D p) (ξ : ℝ) {η : ℝ} (hη : 0 < η) (hu : η < 1)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hle : ∀ x, f x ≤ 1) (hoff : ∀ x : ℝ, η < ‖eval p x - (ξ:ℂ)‖ → f x ≤ 0) :
    (∫ x in (0:ℝ)..1, f x) ≤ logLoss m η := by
  by_cases hb : |ξ| ≤ 2
  · obtain ⟨hi,ha,hlog⟩ := h.logMean ξ
    have hc := log_pos ((one_lt_div hη).mpr (by linarith : η < 3))
    unfold logLoss
    rw [le_div_iff₀ hc]
    apply le_trans _ hlog
    rw [← intervalIntegral.integral_mul_const]
    have hcst : (∫ _ in (0:ℝ)..1, log 3) = log 3 := by simp
    conv_rhs => lhs; rw [← hcst]
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hi]
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hf.mul_const _)
      (intervalIntegrable_const.sub hi) ?_
    filter_upwards [ha] with x hx
    by_cases ht : ‖eval p x - (ξ:ℂ)‖ ≤ η
    · have hw := mul_le_of_le_one_left hc.le (hle x)
      rw [log_div (by norm_num) hη.ne'] at hw ⊢
      exact hw.trans (sub_le_sub_left (log_le_log hx ht) _)
    have hr : ‖eval p x - (ξ:ℂ)‖ ≤ 3 :=
      (norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [h.valued x])
    exact (mul_nonpos_of_nonpos_of_nonneg (hoff x (lt_of_not_ge ht)) hc.le).trans
      (sub_nonneg.mpr (log_le_log hx hr))
  · apply le_trans _ (h.logLoss_nonneg hη hu)
    have he : (∫ _ in (0:ℝ)..1, (0:ℝ)) = 0 := by simp
    conv_rhs => rw [← he]
    apply intervalIntegral.integral_mono_on zero_le_one hf intervalIntegrable_const
    intro x _
    apply hoff
    have hr := norm_sub_norm_le (ξ:ℂ) (eval p x)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at hr
    linarith [h.valued x]


theorem sublevel (h : SparseSlope m D p) (ξ : ℝ) {η : ℝ} (hη : 0 < η) (hu : η < 1) :
    (volume.restrict (Set.Ioc (0:ℝ) 1)).real {x : ℝ | ‖eval p x - (ξ:ℂ)‖ ≤ η} ≤
    logLoss m η := by
  let U := {x : ℝ | ‖eval p x - (ξ:ℂ)‖ ≤ η}
  have hm : MeasurableSet U := isClosed_le ((h.mem.continuous_eval le_rfl).sub
    (continuous_const (y := (ξ:ℂ)))).norm continuous_const |>.measurableSet
  rw [← integral_indicator_one hm, ← intervalIntegral.integral_of_le zero_le_one]
  apply h.estimate ξ hη hu
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply IntegrableOn.indicator _ hm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_const
  · intro x
    by_cases hx : x ∈ U <;> simp [hx]
  · intro x hx
    have hn : x ∉ U := not_le.mpr hx
    simp [hn]

end SparseSlope
end KAM.Supplement
