import KAM.Supplement.SlopeLog
import KAM.I.ShellReal

/-! A complex regularization of the reciprocal derivative. -/
noncomputable section
namespace KAM.Supplement
open KAM.I.Strip MeasureTheory Real
open scoped Polynomial

namespace SparseSlope
variable {m L : ℕ} {p : KAM.I.Strip.Seq}

lemma memD (h : SparseSlope m L p) : Mem 0 (D p) := by
  obtain ⟨S,_,hS⟩ := h.terms
  refine summable_of_ne_finset_zero (s := S) ?_
  intro i hi
  change weight 0 i * ‖mode i * p i‖ = 0
  rw [not_not.mp (mt (hS i) hi), mul_zero, norm_zero, mul_zero]

lemma deriv_bound (h : SparseSlope m L p) (x : ℝ) : ‖eval (D p) x‖ ≤ 2 * π * L := by
  refine (h.memD.eval_bound (by simp : |(x:ℂ).im| ≤ (0:ℝ))).trans ?_
  calc
    _ ≤ ∑' i : ℤ, 2 * π * L * ‖p i‖ := by
      refine h.memD.summable.tsum_le_tsum ?_
        ((h.mem.abs_summable le_rfl).mul_left (2 * π * L))
      intro i
      change weight 0 i * ‖mode i * p i‖ ≤ _
      rw [norm_mul, norm_mode]
      simp only [weight, mul_zero, zero_mul, Real.exp_zero, one_mul]
      by_cases he : p i = 0
      · simp [he]
      have hL : |(i:ℝ)| ≤ L := by
        have he' : i.natAbs ≤ L := le_of_not_gt (mt (h.cutoff i) he)
        exact_mod_cast (show |i| ≤ (L:ℤ) by rw [abs_le]; constructor <;> omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) (norm_nonneg _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      exact mul_le_of_le_one_right (by positivity) h.upper

def shield (p : KAM.I.Strip.Seq) (ξ τ x : ℝ) : ℂ :=
  (eval p x - (ξ:ℂ)) + Complex.I * (τ:ℂ)

lemma shield_below (h : SparseSlope m L p) (ξ τ x : ℝ) :
    τ ≤ ‖shield p ξ τ x‖ ∧ ‖eval p x - (ξ:ℂ)‖ ≤ ‖shield p ξ τ x‖ := by
  have him := Complex.abs_im_le_norm (shield p ξ τ x)
  have hre := Complex.abs_re_le_norm (shield p ξ τ x)
  rw [shield, ← h.real.eval_real x] at him hre ⊢
  simp only [Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, one_mul, sub_zero, add_zero, zero_add] at him hre
  refine ⟨(le_abs_self _).trans him, ?_⟩
  conv_lhs => rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hre

lemma shield_ne (h : SparseSlope m L p) (ξ : ℝ) {τ : ℝ} (ht : 0 < τ) (x : ℝ) :
    shield p ξ τ x ≠ 0 := norm_pos_iff.mp (ht.trans_le (h.shield_below ξ τ x).1)

lemma shield_cont (h : SparseSlope m L p) (ξ τ : ℝ) : Continuous (shield p ξ τ) :=
  ((h.mem.continuous_eval le_rfl).sub continuous_const).add continuous_const

lemma shield_deriv (h : SparseSlope m L p) (ξ τ x : ℝ) :
    HasDerivAt (shield p ξ τ) (eval (D p) x) x :=
  ((KAM.I.Shell.deriv_at_axis h.mem h.memD x).sub_const _).add_const _

lemma shield_average (h : SparseSlope m L p) (ξ : ℝ)
    {τ η : ℝ} (ht : 0 < τ) (hη : 0 < η) (hu : η < 1) :
    (∫ x in (0:ℝ)..1, τ / ‖shield p ξ τ x‖) ≤ logLoss m η + τ / η := by
  have hi : Continuous (fun x => τ / ‖shield p ξ τ x‖) :=
    continuous_const.div (h.shield_cont ξ τ).norm (fun x => norm_ne_zero_iff.mpr (h.shield_ne ξ ht x))
  have hb : (∫ x in (0:ℝ)..1, (τ / ‖shield p ξ τ x‖ - τ / η)) ≤ logLoss m η := by
    apply h.estimate ξ hη hu ((hi.sub continuous_const).intervalIntegrable 0 1)
    · intro x
      have he := (h.shield_below ξ τ x).1
      exact (sub_le_self _ (by positivity)).trans ((div_le_one (ht.trans_le he)).mpr he)
    · intro x hx
      exact sub_nonpos.mpr (div_le_div_of_nonneg_left ht.le hη
        (hx.le.trans (h.shield_below ξ τ x).2))
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul, sub_le_iff_le_add] at hb
  exact hb

end SparseSlope
end KAM.Supplement
