import KAM.I.StripAlgebra
import KAM.I.StripSeries
import KAM.I.StripEval

/-! Evaluation of absolutely convergent sums and the convolution powers. -/
noncomputable section
namespace KAM.I.Strip

variable {ρ : ℝ} {z : ℂ} {f : Seq}

theorem eval_scale (f : Seq) (a z : ℂ) : eval (a • f) z = a * eval f z := by
  simp only [eval, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

theorem eval_spike (k : ℤ) (a z : ℂ) : eval (spike k a) z = a * wave k z := by
  unfold eval
  rw [tsum_eq_single k (fun i hi => by simp [spike, hi])]
  simp [spike]

theorem eval_series {ι : Type*} {g : ι → Seq} (hg : ∀ i, Mem ρ (g i))
    (hs : Summable fun i => size ρ (g i)) (hz : |z.im| ≤ ρ) :
    eval (series g) z = ∑' i, eval (g i) z := by
  let p := fun i k => g i k * wave k z
  have hp : Summable (Function.uncurry p) :=
    Summable.of_norm_bounded (series_majorant hg hs) fun q => term_bound (g q.1) hz q.2
  unfold eval series
  simp_rw [← tsum_mul_right]
  exact hp.tsum_comm

def power (f : Seq) : ℕ → Seq
  | 0 => spike 0 1
  | n+1 => conv (power f n) f

theorem Mem.power_bound (hf : Mem ρ f) (hρ : 0 ≤ ρ) (n : ℕ) :
    Mem ρ (power f n) ∧ size ρ (power f n) ≤ size ρ f ^ n := by
  induction n with
  | zero =>
    rw [power, pow_zero]
    refine ⟨summable_spike _ _ _, ?_⟩
    change (∑' k, weight ρ k * ‖spike 0 1 k‖) ≤ _
    simp only [sum_spike, weight_zero, norm_one, mul_one, le_refl]
  | succ n ih =>
    have h := ih.1.product hf hρ
    rw [power, pow_succ]
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right ih.2 (size_nonneg _ _))⟩

theorem Mem.eval_power (hf : Mem ρ f) (hz : |z.im| ≤ ρ) (n : ℕ) :
    eval (power f n) z = eval f z ^ n := by
  induction n with
  | zero => simp [power, eval_spike, wave, mode]
  | succ n ih =>
    rw [power, ((hf.power_bound ((abs_nonneg _).trans hz) n).1.eval_conv hf hz), ih, pow_succ]

end KAM.I.Strip
