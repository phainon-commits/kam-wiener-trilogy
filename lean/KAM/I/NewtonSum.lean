import KAM.I.NewtonIteration
import KAM.I.StripLimit

/-! Summation of displacement and slope costs and passage to the exact equation. -/
noncomputable section
namespace KAM.I.Newton
open Strip Filter Topology

variable {r s τ C γ e ω : ℝ} {F u : Strip.Seq} {U : ℕ → Strip.Seq}

theorem Setup.slope_budget (a : Setup ω τ γ C r s e F) :
    Summable (fun n => budget τ C s e n / 2) ∧
      (∑' n, budget τ C s e n / 2) ≤ cost τ C s * e := by
  have h₀ := budget_nonneg τ a.positive a.loss_pos a.error
  have he := budget_decay a.tau a.positive a.loss_pos a.error a.initial
  have hh (n : ℕ) : ∑ i ∈ Finset.range n, budget τ C s e i / 2 ≤ cost τ C s * e := by
    have h (i) : budget τ C s e i / 2 ≤ budget τ C s e i - budget τ C s e (i+1) := by
      linarith [(he i).2]
    refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
    rw [Finset.sum_range_sub' (budget τ C s e)]
    simpa [budget, errors] using (sub_le_self (budget τ C s e 0) (h₀ n))
  have hs := summable_of_sum_range_le (fun n => div_nonneg (h₀ n) (by norm_num)) hh
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hh)⟩

theorem Setup.sums (a : Setup ω τ γ C r s e F)
    (h : ∀ i, State ω τ C r s e F i (U i))
    (ha : ∀ i, Advance ω τ C r s e F i (U i) (U (i+1))) :
    Summable (fun i => size r (inc U i)) ∧
    (∑' i, size r (inc U i)) ≤ s * (cost τ C s * e) ∧
    Summable (fun i => size r (inc (fun n => D (U n)) i)) ∧
    (∑' i, size r (inc (fun n => D (U n)) i)) ≤ cost τ C s * e := by
  have h₁ (i) : size r (inc U i) ≤ s * (budget τ C s e i / 2) := by
    have hr := (width_lower (r := r) a.loss_pos (i+1)).le
    have hr' : width r s (i+1) ≤ width r s i := by
      have hw := width_succ r s i
      rw [inputWidth_eq] at hw
      linarith [Newton.loss_pos a.loss_pos i]
    have hm := (h (i+1)).mem.sub ((h i).mem.restrict hr').1
    refine ((hm.1.restrict hr).2.trans (ha i).size_le).trans ?_
    have hb := derivative_budget τ a.positive a.loss_pos a.error i
    have hσ := Newton.loss_pos a.loss_pos i
    rw [inv_mul_eq_div, div_le_iff₀' hσ] at hb
    have hσ' : loss s i ≤ s := by
      unfold loss
      exact mul_le_of_le_one_right a.loss_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
    exact hb.trans (mul_le_mul_of_nonneg_right hσ'
      (div_nonneg (budget_nonneg τ a.positive a.loss_pos a.error i) (by norm_num)))
  have h₂ (i) : size r (inc (fun n => D (U n)) i) ≤ budget τ C s e i / 2 := by
    have hr := (width_lower (r := r) a.loss_pos (i+1)).le
    have hr' : width r s (i+1) ≤ width r s i := by
      have hw := width_succ r s i
      rw [inputWidth_eq] at hw
      linarith [Newton.loss_pos a.loss_pos i]
    have hm := (h (i+1)).deriv.sub ((h i).deriv.restrict hr').1
    exact (hm.1.restrict hr).2.trans (ha i).slope_le
  obtain ⟨hs,hb⟩ := a.slope_budget
  have hs₁ := hs.mul_left s
  have h₃ := Summable.of_nonneg_of_le (fun _ => size_nonneg _ _) h₁ hs₁
  have h₄ := Summable.of_nonneg_of_le (fun _ => size_nonneg _ _) h₂ hs
  exact ⟨h₃,(h₃.tsum_le_tsum h₁ hs₁).trans
    (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left hb a.loss_pos.le)),
    h₄,(h₄.tsum_le_tsum h₂ hs).trans hb⟩


end KAM.I.Newton
