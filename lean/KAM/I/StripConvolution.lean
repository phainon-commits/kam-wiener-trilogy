import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Weighted convolution on the whole integer lattice. -/
noncomputable section
namespace KAM.I.Strip

def conv (f g : ℤ → ℂ) (k : ℤ) : ℂ := ∑' j, f j * g (k-j)

def pairs : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

variable {W : ℤ → ℝ} {f g : ℤ → ℂ}

/-- The bound also proves absolute convergence on each diagonal.
No lower bound by a constant on W is needed. -/
theorem weighted_conv (hp : ∀ k, 0 < W k) (hs : ∀ i j, W (i+j) ≤ W i * W j)
    (hf : Summable fun k => W k * ‖f k‖) (hg : Summable fun k => W k * ‖g k‖) :
    (∀ k, Summable fun j => ‖f j * g (k-j)‖) ∧
    Summable (fun k => W k * ‖conv f g k‖) ∧
    (∑' k, W k * ‖conv f g k‖) ≤ (∑' k, W k * ‖f k‖) * (∑' k, W k * ‖g k‖) := by
  let u := fun k => W k * ‖f k‖
  let v := fun k => W k * ‖g k‖
  let p := fun z : ℤ × ℤ => u z.1 * v z.2
  let q := fun z : ℤ × ℤ => p (pairs z)
  have hu (k) : 0 ≤ u k := mul_nonneg (hp k).le (norm_nonneg _)
  have hv (k) : 0 ≤ v k := mul_nonneg (hp k).le (norm_nonneg _)
  have sp : Summable p := hf.mul_of_nonneg hg hu hv
  have sq : Summable q := pairs.summable_iff.mpr sp
  have hq (z) : 0 ≤ q z := mul_nonneg (hu _) (hv _)
  obtain ⟨sr, st⟩ := (summable_prod_of_nonneg hq).mp sq
  have he (k j) : W k * ‖f j * g (k-j)‖ ≤ q (k,j) := by
    have ht := hs j (k-j)
    rw [add_sub_cancel] at ht
    change _ ≤ (W j * ‖f j‖) * (W (k-j) * ‖g (k-j)‖)
    rw [norm_mul, mul_mul_mul_comm (W j)]
    exact mul_le_mul_of_nonneg_right ht (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hrow (k) : Summable fun j => ‖f j * g (k-j)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((sr k).div_const (W k))
    intro j
    exact (le_div_iff₀' (hp k)).mpr (he k j)
  have hc (k) : W k * ‖conv f g k‖ ≤ ∑' j, q (k,j) := by
    calc
      _ ≤ W k * ∑' j, ‖f j * g (k-j)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hrow k)) (hp k).le
      _ = ∑' j, W k * ‖f j * g (k-j)‖ := tsum_mul_left.symm
      _ ≤ _ := ((hrow k).mul_left _).tsum_le_tsum (he k) (sr k)
  have hout := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hp k).le (norm_nonneg _)) hc st
  refine ⟨hrow, hout, (hout.tsum_le_tsum hc st).trans_eq ?_⟩
  rw [← sq.tsum_prod]
  exact (pairs.tsum_eq p).trans (hf.tsum_mul_tsum hg sp).symm

end KAM.I.Strip
