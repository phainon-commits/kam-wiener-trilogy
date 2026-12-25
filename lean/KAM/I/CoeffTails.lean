import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace KAM.I.Coeff

/-- Natural Fourier divisor associated with the unit phase z=e(ω). -/
noncomputable def divisor (z : ℂ) (q : ℕ) : ℝ := ‖z^q-1‖

theorem chord_power_le (z : ℂ) (hz : ‖z‖ = 1) (l : ℕ) :
    ‖z^l-1‖ ≤ (l : ℝ)*‖z-1‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h : z^(l+1)-1 = z^l*(z-1)+(z^l-1) := by rw [pow_succ]; ring
    calc
      _ = ‖z^l*(z-1)+(z^l-1)‖ := by rw [h]
      _ ≤ ‖z^l*(z-1)‖+‖z^l-1‖ := norm_add_le _ _
      _ ≤ ‖z-1‖ + (l : ℝ)*‖z-1‖ := by
        rwa [norm_mul, norm_pow, hz, one_pow, one_mul, add_le_add_iff_left]
      _ = (↑(l+1) : ℝ)*‖z-1‖ := by push_cast; ring

theorem divisor_multiple_le (z : ℂ) (hz : ‖z‖ = 1) (l q : ℕ) :
    divisor z (l*q) ≤ (l : ℝ)*divisor z q := by
  unfold divisor
  rw [Nat.mul_comm, pow_mul]
  apply chord_power_le
  rw [norm_pow, hz, one_pow]

/-- The real weighted inverse-square divisor used by the tail test. -/
noncomputable def kernelWeight (z : ℂ) (σ : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ)^(-σ) / divisor z q^2

theorem kernelWeight_multiple (z : ℂ) (hz : ‖z‖ = 1) (σ : ℝ)
    (l q : ℕ) (hl : 0 < l) (hdiv : 0 < divisor z (l*q)) :
    (l : ℝ)^(-σ) / (l : ℝ)^2 * kernelWeight z σ q
      ≤ kernelWeight z σ (l*q) := by
  have hle := divisor_multiple_le z hz l q
  have hlR : 0 < (l : ℝ) := by exact_mod_cast hl
  unfold kernelWeight
  rw [Nat.cast_mul, Real.mul_rpow hlR.le (Nat.cast_nonneg _)]
  calc
    _ = ((l:ℝ)^(-σ)*(q:ℝ)^(-σ)) / ((l:ℝ)*divisor z q)^2 := by
      rw [mul_pow, div_mul_div_comm]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left
      · positivity
      · positivity
      · exact pow_le_pow_left₀ hdiv.le hle 2

/-- The cutoff placement required by the simultaneous input and output
tail tests. The carrier Q−b and output Q both exceed N. -/
theorem star_tail_indices (n N q : ℕ) (hn : 0 < n) (hq : N < q) :
    let Q := (2*n+1)*q
    2*(n-1) < Q ∧ N < Q-(n-1) ∧ N < Q := by
  dsimp only
  have hq1 : 1 ≤ q := by omega
  have hm : (2*n+1)*1 ≤ (2*n+1)*q := Nat.mul_le_mul_left _ hq1
  rw [mul_one] at hm
  have hm' : 2*n + q ≤ (2*n+1)*q := by
    rw [Nat.add_mul, one_mul]
    have h := Nat.mul_le_mul_left (2*n) hq1
    rw [mul_one] at h
    omega
  omega

end KAM.I.Coeff
