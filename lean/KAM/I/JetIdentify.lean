import KAM.I.GridTail
import Mathlib.Tactic.GCongr

/-! Identification of a real polynomial jet along curved tests, on punctured balls. -/
namespace KAM.I.Jet
open Grid
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem diagonal_lip {d : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin d => X) Y)
    {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖A (fun _ => x) - A (fun _ => y)‖ ≤ ‖A‖*d*‖x-y‖ := by
  have hx' : ‖fun _ : Fin d => x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => hx)
  have hy' : ‖fun _ : Fin d => y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => hy)
  have he : ‖(fun _ : Fin d => x) - (fun _ : Fin d => y)‖ ≤ ‖x-y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun _ => le_rfl)
  apply (A.norm_image_sub_le (fun _ => x) (fun _ => y)).trans
  rw [Fintype.card_fin]
  apply mul_le_mul _ he (norm_nonneg _) (by positivity)
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_max_of_le_left (norm_nonneg _)) (max_le hx' hy'))

theorem polynomial_lip {n : ℕ} {P : X → Y} (hp : DegreeLE n P) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖P x-P y‖ ≤ D*‖x-y‖ := by
  obtain ⟨A,hA⟩ := hp
  refine ⟨(∑ d ∈ Finset.range (n+1), ‖A d‖*d)+1,by positivity,?_⟩
  intro x y hx hy
  rw [hA,hA,← Finset.sum_sub_distrib,add_mul,Finset.sum_mul]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun d _ => diagonal_lip (A d) hx hy)).trans
    (le_add_of_nonneg_right (by positivity)))

theorem row_unique (n : ℕ) {c : ℕ → Y}
    (h : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ z : ℝ, 0 < z → z ≤ r →
      ‖row (n+1) c z‖ ≤ ε*z^n) : ∀ j, j ≤ n → c j = 0 := by
  have hn : Continuous (fun z => ‖row (n+1) c z‖) := by
    unfold row
    fun_prop
  intro j hj
  by_contra hne
  have hv := norm_pos_iff.mpr hne
  have he := extractCost_pos n
  let ε := ‖c j‖/(2*extractCost n)
  have hp : 0 < ε := by unfold ε; positivity
  obtain ⟨r,hr,hr'⟩ := h ε hp
  let t := min r 1
  have ht : 0 < t := by unfold t; positivity
  have hall : ∀ z : ℝ, z ∈ Set.Icc 0 t → ‖row (n+1) c z‖ ≤ ε*t^n := by
    have hs : Set.Icc 0 t ⊆ closure (Set.Ioc 0 t) := (closure_Ioc ht.ne).symm.subset
    have hi : Set.Ioc 0 t ⊆ {z : ℝ | ‖row (n+1) c z‖ ≤ ε*t^n} := by
      intro z hz
      exact (hr' z hz.1 (hz.2.trans (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2 _) hp.le)
    exact fun z hz => closure_minimal hi (isClosed_le hn continuous_const) (hs hz)
  have hbound : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      ‖row (n+1) (fun i => t^i • c i) z‖ ≤ ε*t^n := by
    intro z hz hz'
    simpa only [row,mul_pow,smul_smul] using hall (z*t)
      ⟨by positivity,mul_le_of_le_one_left ht.le hz'⟩
  have hb := coeff_bound n hbound j hj
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hb
  have hpow := pow_le_pow_of_le_one ht.le (show t ≤ 1 from min_le_right _ _) hj
  have hq : extractCost n*ε = ‖c j‖/2 := by unfold ε; field_simp
  rw [← mul_assoc,hq] at hb
  linarith [mul_le_mul_of_nonneg_right hpow hv.le, mul_pos (pow_pos ht n) hv]

end KAM.I.Jet
