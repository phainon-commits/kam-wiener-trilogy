import KAM.I.DiffSeries
import KAM.I.DiffPolynomial

/-! Coefficient separation by iterated real differences, avoiding a matrix inverse. -/
namespace KAM.I.Grid
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem row_last (n : ℕ) (c : ℕ → Y) (z : ℝ) :
    row (n+1) c z = row n c z + z^n • c n := Finset.sum_range_succ _ n

theorem row_top (n : ℕ) (h : ℝ) (c : ℕ → Y) :
    diff h n (fun z => row (n+1) c z) 0 =
      (n.factorial*h^n : ℝ) • c n := by
  have hz : diff h n (fun z => row n c z) 0 = 0 := by
    simpa only [one_mul] using row_kill n c 1 h 0
  simp_rw [row_last n]
  rw [diff_add, hz, zero_add, diff_smul h n (fun z => z^n), diff_pow_eq]

/-- The constants are real numbers independent of the target space. -/
noncomputable def topCost (n : ℕ) : ℝ :=
  2^n / (n.factorial * (1/(n+1:ℝ))^n)

noncomputable def extractCost : ℕ → ℝ
  | 0 => 1
  | n+1 => topCost (n+1) + extractCost n * (1+topCost (n+1))

theorem topCost_pos (n : ℕ) : 0 < topCost n := by unfold topCost; positivity

theorem extractCost_pos (n : ℕ) : 0 < extractCost n := by
  induction n with
  | zero => rw [extractCost]; exact one_pos
  | succ n ih =>
    have h := topCost_pos (n+1)
    rw [extractCost]
    positivity

theorem top_bound (n : ℕ) {c : ℕ → Y} {B : ℝ}
    (he : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ‖row (n+1) c z‖ ≤ B) :
    ‖c n‖ ≤ topCost n * B := by
  let h := 1/(n+1:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hh' : (n+1:ℝ)*h = 1 := by unfold h; field_simp
  have hdiff := diff_norm h n (fun z => row (n+1) c z) 0 B (by
    intro j hj
    rw [zero_add]
    exact he _ (by positivity) ((mul_le_mul_of_nonneg_right
      (show (j:ℝ) ≤ n+1 by exact_mod_cast Nat.le_succ_of_le hj) hh.le).trans hh'.le))
  rw [row_top, norm_smul, Real.norm_of_nonneg (by positivity)] at hdiff
  unfold topCost
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (n.factorial : ℝ)*(1/(n+1:ℝ))^n),
    mul_comm ‖c n‖]
  exact hdiff

theorem coeff_bound (n : ℕ) {c : ℕ → Y} {B : ℝ}
    (he : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ‖row (n+1) c z‖ ≤ B) :
    ∀ j, j ≤ n → ‖c j‖ ≤ extractCost n * B := by
  induction n generalizing B with
  | zero =>
    intro j hj
    have hz : j = 0 := by omega
    simpa [hz, extractCost, row] using he 0 le_rfl zero_le_one
  | succ n ih =>
    have hb := (norm_nonneg _).trans (he 0 le_rfl zero_le_one)
    have htop := top_bound (n+1) he
    have ht := topCost_pos (n+1)
    have hc := extractCost_pos n
    intro j hj
    rw [extractCost, add_mul]
    rcases hj.eq_or_lt with rfl|hj'
    · exact htop.trans (le_add_of_nonneg_right (by positivity))
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [mul_assoc]
      refine ih ?_ j (Nat.le_of_lt_succ hj')
      intro z hz hz'
      have he' := he z hz hz'
      rw [row_last (n+1)] at he'
      have he'' := norm_sub_le (row (n+1) c z + z^(n+1) • c (n+1)) (z^(n+1) • c (n+1))
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity)] at he''
      rw [add_mul, one_mul]
      exact he''.trans (add_le_add he'
        ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hz hz')).trans htop))

end KAM.I.Grid
