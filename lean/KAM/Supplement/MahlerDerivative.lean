import KAM.Supplement.MahlerFold
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Complex.Polynomial.GaussLucas

/-! The Mahler inequality for the derivative. -/
noncomputable section
open Polynomial ComplexConjugate
open scoped Polynomial
namespace KAM.Supplement.Mahler

open MeasureTheory Real

lemma folds_prod (c : ℂ) (hc : c ≠ 0) (s : Multiset ℂ) :
    let p := C c * (s.map fun a => X - C a).prod
    p ≠ 0 ∧ ∃ q, Folds p q := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero, mul_one] using
      And.intro (C_ne_zero.mpr hc) (Exists.intro _ (folds_C hc))
  | @cons a s ih =>
    obtain ⟨hp, q, hq⟩ := ih
    obtain ⟨v,hv⟩ := folds_atom a
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_left_comm (C c)]
    exact ⟨mul_ne_zero (X_sub_C_ne_zero _) hp, _, hv.mul hq (X_sub_C_ne_zero _) hp⟩

theorem folds_exists {p : ℂ[X]} (hp : p ≠ 0) : ∃ q, Folds p q := by
  have h := (folds_prod _ (leadingCoeff_ne_zero.mpr hp) p.roots).2
  rwa [← (IsAlgClosed.splits p).eq_prod_roots] at h

lemma Folds.deriv_le {p q : ℂ[X]} (h : Folds p q) {z : ℂ} (hz : ‖z‖ = 1)
    (hp : p.eval z ≠ 0) : ‖(derivative p).eval z‖ ≤ ‖(derivative q).eval z‖ := by
  have hm : ‖slope p z‖ ≤ ‖slope q z‖ := by
    obtain ⟨a,b⟩ := h.compare z hz hp
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, b]
    have e := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs, sq, sq] at e
    exact add_le_add_left e _
  simp only [slope, norm_div, norm_mul, hz, one_mul, h.norm z hz] at hm
  exact (div_le_div_iff_of_pos_right (norm_pos_iff.mpr hp)).mp hm

lemma Folds.mahler {p q : ℂ[X]} (h : Folds p q) : q.mahlerMeasure = p.mahlerMeasure := by
  have hp : p ≠ 0 := by
    intro e
    have hd : q.natDegree = 0 := by rw [h.deg, e, natDegree_zero]
    have z := h.norm 1 norm_one
    rw [e, eval_zero, norm_zero, norm_eq_zero, eq_C_of_natDegree_eq_zero hd, eval_C] at z
    exact h.ne (by rw [eq_C_of_natDegree_eq_zero hd, z, map_zero])
  rw [mahlerMeasure_def_of_ne_zero hp, mahlerMeasure_def_of_ne_zero h.ne]
  congr 2
  apply intervalIntegral.integral_congr
  intro x _
  exact congrArg Real.log (h.norm (circleMap 0 1 x) (by simp [norm_circleMap_zero]))

lemma disk_mahler {p : ℂ[X]} (h : p.rootSet ℂ ⊆ Metric.closedBall 0 1) :
    p.mahlerMeasure = ‖p.leadingCoeff‖ := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Multiset.prod_eq_one, mul_one]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hp,hr⟩ := mem_roots'.mp hz
  apply max_eq_left
  have he : z ∈ p.rootSet ℂ := mem_rootSet.mpr ⟨hp, by simpa using hr.eq_zero⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using h he

lemma Folds.deriv_mahler {p q : ℂ[X]} (h : Folds p q) (hd : 0 < p.natDegree) :
    (derivative q).mahlerMeasure = p.natDegree * p.mahlerMeasure := by
  have hs : q.rootSet ℂ ⊆ Metric.closedBall 0 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hn
    apply h.inner z hn
    simpa using (mem_rootSet.mp hz).2
  have hq : 0 < q.degree := natDegree_pos_iff_degree_pos.mp (h.deg.symm ▸ hd)
  have hr := (rootSet_derivative_subset_convexHull_rootSet hq).trans
    (convexHull_min hs (convex_closedBall _ _))
  rw [disk_mahler hr, leadingCoeff_derivative, norm_mul, Complex.norm_natCast,
    ← disk_mahler hs, h.mahler, h.deg, mul_comm]

lemma ae_eval_ne {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) (2 * π)), p.eval (circleMap 0 1 x) ≠ 0 := by
  rw [← restrict_Ioc_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioc, ae_iff]
  apply Set.Finite.measure_zero _ volume
  simp only [Classical.not_imp, not_not]
  have h := injOn_circleMap_of_abs_sub_le (c := 0) one_ne_zero
    (a := 0) (b := 2 * π) (by simp [abs_of_pos pi_pos])
  rw [Set.uIoc_of_le (by positivity : (0:ℝ) ≤ 2 * π)] at h
  apply Set.Finite.of_finite_image (f := circleMap 0 1) _ (h.mono (fun _ e => e.1))
  apply p.roots.finite_toSet.subset
  rintro _ ⟨x, ⟨_, h0⟩, rfl⟩
  exact (mem_roots hp).mpr h0

theorem derivative_bound (p : ℂ[X]) :
    (derivative p).mahlerMeasure ≤ p.natDegree * p.mahlerMeasure := by
  by_cases hd : p.natDegree = 0
  · simp [derivative_eq_zero.mpr hd, hd]
  have hp : p ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨q,h⟩ := folds_exists hp
  have hp' := mt derivative_eq_zero.mp hd
  have hq' : derivative q ≠ 0 := by rwa [Ne, derivative_eq_zero, h.deg]
  rw [← h.deriv_mahler (Nat.pos_of_ne_zero hd), mahlerMeasure_def_of_ne_zero hp',
    mahlerMeasure_def_of_ne_zero hq', Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_ae_restrict (by positivity)
    (intervalIntegrable_mahlerMeasure _) (intervalIntegrable_mahlerMeasure _)
  filter_upwards [ae_eval_ne hp, ae_eval_ne hp'] with x hx hx'
  exact Real.log_le_log (norm_pos_iff.mpr hx') (h.deriv_le (by simp [norm_circleMap_zero]) hx)

end KAM.Supplement.Mahler
