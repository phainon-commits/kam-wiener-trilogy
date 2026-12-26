import KAM.I.NewtonCosts
import KAM.I.FluxNewton

/-! Quantitative width and error schedules for the analytic Newton process. -/
noncomputable section
namespace KAM.I.Newton

/-- The step consumes seven equal parts. The total consumption is 14s. -/
def loss (s : ℝ) (i : ℕ) := s * (1/2:ℝ)^i
def width (r s : ℝ) (i : ℕ) := r + 14 * loss s i
def ratio (τ : ℝ) : ℝ := 2 * ((1/2:ℝ)^(-τ))^2
def cost (τ C s : ℝ) := 16040 * s⁻¹ * (scale τ C s)^2
def errors (τ C s e : ℝ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) e (fun n x => cost τ C (loss s n) * x^2)

theorem errors_succ (τ C s e : ℝ) (n : ℕ) :
    errors τ C s e (n+1) = cost τ C (loss s n) * (errors τ C s e n)^2 := rfl

def budget (τ C s e : ℝ) (i : ℕ) := cost τ C (loss s i) * errors τ C s e i

variable {τ C s e r : ℝ}

@[simp] theorem loss_zero (s : ℝ) : loss s 0 = s := by simp [loss]

theorem loss_pos (hs : 0 < s) (n : ℕ) : 0 < loss s n := by unfold loss; positivity

theorem loss_succ (s : ℝ) (n : ℕ) : loss s (n+1) = loss s n * (1/2) := by
  unfold loss
  rw [pow_succ, mul_assoc]

theorem width_succ (r s : ℝ) (n : ℕ) :
    inputWidth (width r s (n+1)) (loss s n) = width r s n := by
  rw [inputWidth_eq, width, width, loss_succ]
  ring

theorem width_lower (hs : 0 < s) (n : ℕ) : r < width r s n := by
  have h := loss_pos hs n
  unfold width
  linarith

theorem width_upper (hs : 0 < s) (n : ℕ) : width r s n ≤ r + 14*s := by
  have h := mul_le_of_le_one_right hs.le
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n))
  unfold width loss
  linarith

theorem ratio_lower (hτ : 0 ≤ τ) : 1 ≤ ratio τ := by
  have h : (1:ℝ) ≤ (1/2:ℝ)^(-τ) := by
    rw [Real.rpow_neg (by norm_num)]
    exact one_le_inv₀ (by positivity) |>.mpr (Real.rpow_le_one (by norm_num) (by norm_num) hτ)
  unfold ratio
  nlinarith

theorem cost_pos (τ : ℝ) (hc : 0 < C) (hs : 0 < s) : 0 < cost τ C s := by
  unfold cost scale
  positivity

theorem cost_succ (τ C : ℝ) (hs : 0 < s) (n : ℕ) :
    cost τ C (loss s (n+1)) = cost τ C (loss s n) * ratio τ := by
  unfold cost scale ratio
  rw [loss_succ, Real.mul_rpow (loss_pos hs n).le (by norm_num)]
  simp only [mul_inv_rev, inv_div, div_one]
  ring

theorem cost_index (τ C : ℝ) (hs : 0 < s) (n : ℕ) :
    cost τ C (loss s n) = cost τ C s * ratio τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [cost_succ τ C hs, ih, pow_succ, mul_assoc]

theorem errors_nonneg (τ : ℝ) (hc : 0 < C) (hs : 0 < s) (he : 0 ≤ e) (n : ℕ) :
    0 ≤ errors τ C s e n := by
  cases n with
  | zero => exact he
  | succ n => exact mul_nonneg (cost_pos τ hc (loss_pos hs n)).le (sq_nonneg _)

theorem budget_nonneg (τ : ℝ) (hc : 0 < C) (hs : 0 < s) (he : 0 ≤ e) (n : ℕ) :
    0 ≤ budget τ C s e n :=
  mul_nonneg (cost_pos τ hc (loss_pos hs n)).le (errors_nonneg τ hc hs he n)

theorem budget_succ (τ C e : ℝ) (hs : 0 < s) (n : ℕ) :
    budget τ C s e (n+1) = budget τ C s e n * (ratio τ * budget τ C s e n) := by
  unfold budget
  rw [errors_succ, cost_succ τ C hs]
  ring

theorem budget_decay (hτ : 0 ≤ τ) (hc : 0 < C) (hs : 0 < s) (he : 0 ≤ e)
    (hsmall : cost τ C s * ratio τ * e ≤ 1/2) (n : ℕ) :
    budget τ C s e n ≤ cost τ C s * e ∧
    budget τ C s e (n+1) ≤ budget τ C s e n / 2 := by
  have hr := ratio_lower hτ
  have hr₀ : 0 ≤ ratio τ := by linarith
  have ht (n : ℕ) (h : budget τ C s e n ≤ cost τ C s * e) :
      budget τ C s e (n+1) ≤ budget τ C s e n / 2 := by
    rw [budget_succ τ C e hs, div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (budget_nonneg τ hc hs he n)
    exact (mul_le_mul_of_nonneg_left h hr₀).trans (by linarith)
  induction n with
  | zero =>
    have h : budget τ C s e 0 ≤ cost τ C s * e := by simp [budget, errors]
    exact ⟨h, ht 0 h⟩
  | succ n ih =>
    have h : budget τ C s e (n+1) ≤ cost τ C s * e := by
      linarith [ih.1, ih.2, budget_nonneg τ hc hs he n]
    exact ⟨h, ht _ h⟩

theorem weighted_sum (hτ : 0 ≤ τ) (hc : 0 < C) (hs : 0 < s) (he : 0 ≤ e)
    (hsmall : cost τ C s * ratio τ * e ≤ 1/2) {v : ℝ} (hv : 0 ≤ v) :
    Summable (fun i => v^i * errors τ C s e i) ∧
      (∑' i, v^i * errors τ C s e i) ≤ e * ∑' i, Flux.envelope v i := by
  refine Flux.weighted_defects (cost_pos τ hc hs).le (ratio_lower hτ)
    (errors_nonneg τ hc hs he) ?_ hsmall hv
  intro n
  rw [errors_succ, cost_index τ C hs]

theorem derivative_budget (τ : ℝ) (hc : 0 < C) (hs : 0 < s) (he : 0 ≤ e) (i : ℕ) :
    (loss s i)⁻¹ * (120 * (scale τ C (loss s i))^2 * errors τ C s e i) ≤
      budget τ C s e i / 2 := by
  have h := budget_nonneg τ hc hs he i
  unfold budget cost at *
  linarith

theorem step_small (τ : ℝ) (hc : 0 < C) (hs : 0 < s) (he : 0 ≤ e) (i : ℕ)
    (h : budget τ C s e i ≤ 1/16) :
    40 * (scale τ C (loss s i))^2 * errors τ C s e i ≤ loss s i := by
  have h₀ := budget_nonneg τ hc hs he i
  have hx := loss_pos hs i
  have hl : (loss s i)⁻¹ * (40 * (scale τ C (loss s i))^2 * errors τ C s e i) ≤ 1 := by
    unfold budget cost at h h₀
    linarith
  rw [inv_mul_eq_div, div_le_iff₀ hx, one_mul] at hl
  exact hl

end KAM.I.Newton
