import KAM.II.TransferPrefix

/-! A second moment measured in units of the progression spacing. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω ρ σ M N P L : ℝ} {u x y b : Strip.Seq}

def extra (P : ℝ) (i : ℤ) := 2*(1+((i:ℝ)/P)^2)
def W (ρ P : ℝ) (i : ℤ) := extra P i * weight ρ i
def Total (ρ P M : ℝ) (x : Strip.Seq) : Prop :=
  Summable (fun i => W ρ P i * ‖x i‖) ∧ (∑' i, W ρ P i * ‖x i‖) ≤ M

theorem extra_ge (P : ℝ) (i : ℤ) : 2 ≤ extra P i := by
  unfold extra
  linarith [sq_nonneg ((i:ℝ)/P)]

theorem W_pos (ρ P : ℝ) (i : ℤ) : 0 < W ρ P i :=
  mul_pos (by linarith [extra_ge P i]) (weight_pos _ _)

theorem extra_add (P : ℝ) (i j : ℤ) :
    extra P (i+j) ≤ extra P i * extra P j := by
  unfold extra
  rw [Int.cast_add,add_div]
  nlinarith [sq_nonneg ((i:ℝ)/P-j/P),sq_nonneg ((i:ℝ)/P*(j/P))]

theorem W_add (hp : 0 ≤ ρ) (P : ℝ) (i j : ℤ) :
    W ρ P (i+j) ≤ W ρ P i * W ρ P j := by
  unfold W
  rw [mul_mul_mul_comm (extra P i)]
  exact mul_le_mul (extra_add P i j) (weight_add hp i j) (weight_pos _ _).le
    (by unfold extra; positivity)
theorem W_mul (ρ P : ℝ) (i : ℤ) :
    W ρ P i * ‖x i‖ = 2 * mass ρ x i + (2/P^2) * ((i:ℝ)^2 * mass ρ x i) := by
  unfold W extra mass
  rw [div_pow]
  ring

theorem Total.mono (h : Total ρ P M x) (hl : M ≤ N) : Total ρ P N x :=
  ⟨h.1,h.2.trans hl⟩

theorem Total.nn (h : Total ρ P M x) : 0 ≤ M :=
  (tsum_nonneg (fun i => mul_nonneg (W_pos ρ P i).le (norm_nonneg (x i)))).trans h.2

theorem Total.strip (h : Total ρ P M x) : Mem ρ x ∧ size ρ x ≤ M := by
  have he (i : ℤ) : mass ρ x i ≤ W ρ P i * ‖x i‖ := by
    rw [W,mul_assoc]
    exact le_mul_of_one_le_left (mass_nonneg ρ x i) (by linarith [extra_ge P i])
  have hm := Summable.of_nonneg_of_le (mass_nonneg _ _) he h.1
  exact ⟨hm,(hm.tsum_le_tsum he h.1).trans h.2⟩

theorem Total.product (h : Total ρ P M x) (k : Total ρ P N y) (hr : 0 ≤ ρ) :
    Total ρ P (M*N) (conv x y) := by
  obtain ⟨_,ha,hb⟩ := weighted_conv (W_pos ρ P) (W_add hr P) h.1 k.1
  exact ⟨ha,hb.trans (mul_le_mul h.2 k.2
    (tsum_nonneg (fun i => mul_nonneg (W_pos _ _ _).le (norm_nonneg _))) h.nn)⟩
theorem Total.add (h : Total ρ P M x) (k : Total ρ P N y) :
    Total ρ P (M+N) (x+y) := by
  have he (i : ℤ) : W ρ P i * ‖(x+y) i‖ ≤ W ρ P i * ‖x i‖ + W ρ P i * ‖y i‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (W_pos _ _ _).le
  have hm := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (W_pos _ _ _).le (norm_nonneg _)) he (h.1.add k.1)
  exact ⟨hm,(hm.tsum_le_tsum he (h.1.add k.1)).trans
    ((h.1.tsum_add k.1).trans_le (add_le_add h.2 k.2))⟩

theorem Total.neg (h : Total ρ P M x) : Total ρ P M (-x) := by
  simpa [Total] using h

theorem Total.translated (h : Total ρ P M x) (ω : ℝ) : Total ρ P M (translate ω x) := by
  simpa [Total,translate,norm_mul,wave_real] using h

theorem total_unit (ρ P : ℝ) : Total ρ P 2 unit := by
  refine ⟨summable_spike _ _ _,?_⟩
  rw [unit,sum_spike,W,extra,weight_zero]
  norm_num

end KAM.II.Transfer
