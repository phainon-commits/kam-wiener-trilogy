import KAM.Supplement.SlopeOsc
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative oscillation with support size up to a constant plus
one millionth of the logarithm of the large denominator. -/
noncomputable section
namespace KAM.Supplement
open KAM.I.Strip MeasureTheory Real
open KAM.III.Profile Filter Topology
open scoped ComplexConjugate


theorem log_margin : 0.004 * log 2 < 0.003 := by
  have h : log 2 < 0.75 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.75)
    linarith
  linarith

theorem logLoss_eventual {c : ℝ} (hc : 0.004 * log 2 < c) (s : ℝ) :
    ∀ᶠ P : ℝ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ 0.000001 * log P + s →
      logLoss m (P ^ (-0.0005 : ℝ)) < c := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hgap : 0 < 0.0005 * c - 0.000002 * log 2 := by linarith
  let ε := (0.0005 * c - 0.000002 * log 2) / 2
  have hε : 0 < ε := half_pos hgap
  have hsmall := Real.isLittleO_log_id_atTop.def hε
  filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually hsmall,
    tendsto_log_atTop.eventually_gt_atTop (24 * s),
    tendsto_log_atTop.eventually_gt_atTop (2 * s * log 2 / ε)] with P hP hlo hs he
  intro m hm hcount
  have hp := zero_lt_one.trans hP
  have hL := log_pos hP
  have hlog : log (12 * m) ≤ ε * log P := by
    have hle : 12 * (m:ℝ) ≤ log P := by linarith
    simp only [id_eq, Real.norm_eq_abs, abs_of_pos hL] at hlo
    exact (Real.log_le_log (by positivity) hle).trans ((le_abs_self _).trans hlo)
  have hlog2 := mul_le_mul_of_nonneg_right hcount h2.le
  have hpε := (div_lt_iff₀ hε).mp he
  have hdiv : 0 < log (3 / P ^ (-0.0005:ℝ)) := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_rpow hp]
    linarith
  rw [logLoss, div_lt_iff₀ hdiv, Real.log_div (by norm_num) (by positivity), Real.log_rpow hp]
  have hc' : 0 < c := lt_trans (by positivity) hc
  have hg : 2 * ε = 0.0005 * c - 0.000002 * log 2 := by unfold ε; ring
  linarith [mul_pos hc' h3, congrArg (fun x => x * log P) hg]


theorem oscError_eventual {c : ℝ} (hc : 0.004 * log 2 < c) (s C : ℝ) :
    ∀ᶠ P : ℝ in atTop, ∀ m L : ℕ, ∀ R δ : ℝ,
      0 < m → (m:ℝ) ≤ 0.000001 * log P + s →
      δ ≤ C * P ^ (-0.002 : ℝ) → (L:ℝ) / R ≤ C * P ^ (-0.002 : ℝ) →
      oscError m L R δ (P ^ (-0.00075 : ℝ)) (P ^ (-0.0005 : ℝ)) < c := by
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  have hu : Tendsto (fun P : ℝ =>
      P ^ (-0.00025:ℝ) + C * P ^ (-0.00125:ℝ) + 2 * π * C * P ^ (-0.0005:ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.00025)).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.00125)).const_mul C)).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.0005)).const_mul (2 * π * C))
  filter_upwards [logLoss_eventual hb s, eventually_gt_atTop 1,
    hu.eventually (gt_mem_nhds (sub_pos.mpr hbc))] with P hlog hP hh
  intro m L R δ hm hn hδ hL
  have hp := zero_lt_one.trans hP
  have hτ : 0 < P ^ (-0.00075:ℝ) := by positivity
  have ha : P ^ (-0.00075:ℝ) / P ^ (-0.0005:ℝ) = P ^ (-0.00025:ℝ) := by
    rw [← Real.rpow_sub hp]
    norm_num
  have hd : δ / P ^ (-0.00075:ℝ) ≤ C * P ^ (-0.00125:ℝ) := by
    refine (div_le_div_of_nonneg_right hδ hτ.le).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub hp]
    norm_num
  have he : 2 * π * (L / R) / (P ^ (-0.00075:ℝ)) ^ 2 ≤ 2 * π * C * P ^ (-0.0005:ℝ) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL
      (show 0 ≤ 2 * π by positivity)) (sq_nonneg _)).trans_eq ?_
    rw [← mul_assoc, mul_div_assoc, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp]
    norm_num
  rw [oscError, ha]
  linarith [hlog m hm hn]

theorem small_coefficient (s C : ℝ) :
    ∀ᶠ P : ℝ in atTop, ∀ {m L : ℕ} {p : KAM.I.Strip.Seq},
      SparseSlope m L p → (m:ℝ) ≤ 0.000001 * log P + s →
      ∀ (ξ : ℝ) {F F' : ℝ → ℂ}, (∀ x : ℝ, HasDerivAt F (F' x) x) → Continuous F' →
      F 1 = F 0 → (∀ x, ‖F x‖ = 1) → ∀ {R δ : ℝ}, 0 < R →
      δ ≤ C * P ^ (-0.002 : ℝ) → (L:ℝ) / R ≤ C * P ^ (-0.002 : ℝ) →
      (∀ x : ℝ, ‖F' x - Complex.I * R * (eval p x - (ξ:ℂ)) * F x‖ ≤ R * δ) →
      ‖∫ x in (0:ℝ)..1, F x‖ < 0.003 := by
  filter_upwards [oscError_eventual log_margin s C, eventually_gt_atTop 1] with P hb hP
  intro m L p hp hm ξ F F' hf hc hper hnorm R δ hR hd hL ha
  have := zero_lt_one.trans hP
  refine lt_of_le_of_lt ?_ (hb m L R δ hp.sizeable.1 hm hd hL)
  exact hp.oscillation ξ hf hc hper hnorm hR (by positivity) (by positivity)
    (rpow_lt_one_of_one_lt_of_neg hP (by norm_num)) ha

end KAM.Supplement
