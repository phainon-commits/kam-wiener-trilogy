import KAM.I.FitReality

/-! Rectangular convergence without interchange of contour integrals. -/
open Filter Topology Metric
namespace KAM.I.Fit
open Grid
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {B x y : ℝ}

theorem row_sub (n : ℕ) (a b : ℕ → Y) (x : ℝ) :
    row n a x - row n b x = row n (fun i => a i - b i) x := by
  simp only [row,smul_sub,Finset.sum_sub_distrib]

theorem rectangular {a : ℕ → ℕ → Y} {b : ℕ → Y} {z : Y}
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (hb : ∀ i j, ‖a i j‖ ≤ B)
    (hi : ∀ i, Tendsto (fun n => row n (a i) y) atTop (𝓝 (b i)))
    (ho : Tendsto (fun n => row n b x) atTop (𝓝 z)) (m : ℕ) :
    Tendsto (fun n => rect (m+(n+1)) (n+1) a x y) atTop (𝓝 z) := by
  have h (i n : ℕ) : ‖row n (a i) y - b i‖ ≤ |y|^n * (2*B) := by
    rw [norm_sub_rev]
    simpa using row_remainder (t := 1) hy (hb i)
      (by simpa using hi i : Tendsto (fun j => (1:ℝ) • row j (a i) y) atTop (𝓝 (b i))) n
  have he (n : ℕ) :
      ‖rect (m+(n+1)) (n+1) a x y - row (m+(n+1)) b x‖ ≤ 2 * (|y|^(n+1) * (2*B)) := by
    rw [rect,row_sub]
    exact row_norm hx (fun i => h i (n+1)) _
  have ht : Tendsto (fun n : ℕ => 2 * (|y|^(n+1) * (2*B))) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg y)
      (show |y| < 1 by linarith)
    simpa only [pow_succ,zero_mul,mul_zero] using
      (((hp.mul_const |y|).mul_const (2*B)).const_mul 2)
  have h0 := squeeze_zero (fun n => norm_nonneg _) he ht
  have h1 := tendsto_zero_iff_norm_tendsto_zero.mpr h0
  have h2 : Tendsto (fun n => m+(n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => (Nat.le_succ n).trans (Nat.le_add_left (n+1) m)) tendsto_id
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h1.add (ho.comp h2)

end KAM.I.Fit
