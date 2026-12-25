import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform summation of the normalized Newton defects. -/
namespace KAM.I.Flux
open Filter Topology

noncomputable def envelope (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => envelope v n * (v * (1/2:ℝ)^(n+1))

theorem envelope_summable (v : ℝ) : Summable (envelope v) := by
  have h : Tendsto (fun n : ℕ => v * (1/2:ℝ)^(n+1)) atTop (𝓝 0) := by
    have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    simpa [Function.comp_def] using (h₀.comp (tendsto_add_atTop_nat 1)).const_mul v
  have h₁ := (h.norm.eventually (gt_mem_nhds
    (show ‖(0:ℝ)‖ < 1/2 by norm_num)))
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  filter_upwards [h₁] with n hn
  rw [envelope, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hn) (norm_nonneg _)

/-- C includes the initial strip scale, R is the fixed loss per step,
and v can be any nonnegative weight (including those larger than R). -/
theorem weighted_defects {X : ℕ → ℝ} {C R : ℝ}
    (hc : 0 ≤ C) (hr : 1 ≤ R) (hx : ∀ n, 0 ≤ X n)
    (hstep : ∀ n, X (n+1) ≤ C * R^n * (X n)^2)
    (hsmall : C * R * X 0 ≤ 1/2) {v : ℝ} (hv : 0 ≤ v) :
    Summable (fun i => v^i * X i) ∧
    (∑' i, v^i * X i) ≤ X 0 * ∑' i, envelope v i := by
  have hr₀ : 0 < R := lt_of_lt_of_le zero_lt_one hr
  let Y := fun n : ℕ => C * R^(n+1) * X n
  have hy (n : ℕ) : Y n ≤ (1/2:ℝ)^(n+1) := by
    induction n with
    | zero => simpa [Y] using hsmall
    | succ n ih =>
      have hy0 : 0 ≤ Y n := by unfold Y; exact mul_nonneg (by positivity) (hx _)
      have hhalf : Y n ≤ 1/2 := ih.trans
        (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
      calc
        Y (n+1) ≤ C * R^(n+1+1) * (C * R^n * (X n)^2) :=
          mul_le_mul_of_nonneg_left (hstep n) (by positivity)
        _ = Y n * Y n := by unfold Y; ring
        _ ≤ (1/2:ℝ)^(n+1) * (1/2) := mul_le_mul ih hhalf hy0 (by positivity)
        _ = _ := (pow_succ _ _).symm
  have hinc (n : ℕ) : X (n+1) ≤ X n * (1/2:ℝ)^(n+1) := by
    calc
      X (n+1) ≤ C * R^n * (X n)^2 := hstep n
      _ ≤ C * R^n * (X n)^2 * R := le_mul_of_one_le_right (by positivity) hr
      _ = X n * Y n := by unfold Y; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hy n) (hx _)
  have hb (n : ℕ) : v^n * X n ≤ X 0 * envelope v n := by
    induction n with
    | zero => simp [envelope]
    | succ n ih =>
      calc
        v^(n+1) * X (n+1) ≤ v^(n+1) * (X n * (1/2:ℝ)^(n+1)) :=
          mul_le_mul_of_nonneg_left (hinc n) (by positivity)
        _ = v^n * X n * (v * (1/2:ℝ)^(n+1)) := by ring
        _ ≤ X 0 * envelope v n * (v * (1/2:ℝ)^(n+1)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ = _ := by rw [envelope, mul_assoc]
  have hs := (envelope_summable v).mul_left (X 0)
  have hs' := Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hv n) (hx n)) hb hs
  exact ⟨hs', (hs'.tsum_le_tsum hb hs).trans_eq (tsum_mul_left)⟩

end KAM.I.Flux
