import KAM.I.StripRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Rotation divisors, the nearest-integer metric, and rational determinants. -/
noncomputable section
namespace KAM.I.Strip

def residue (ω : ℝ) (k : ℤ) : ℝ := k * ω - (round (k * ω) : ℤ)

def err (ω : ℝ) (k : ℤ) : ℝ := |residue ω k|

def chord (ω : ℝ) (k : ℤ) : ℝ := ‖symbol ω k‖

variable {ω : ℝ} {i j k : ℤ}

theorem err_nonneg (ω : ℝ) (k : ℤ) : 0 ≤ err ω k := abs_nonneg _

theorem err_half (ω : ℝ) (k : ℤ) : err ω k ≤ 1/2 := abs_sub_round _

theorem err_pos (hω : Irrational ω) (hk : k ≠ 0) : 0 < err ω k :=
  abs_pos.mpr (sub_ne_zero.mpr ((hω.intCast_mul hk).ne_int _))

theorem err_sub (ω : ℝ) (i j : ℤ) :
    err ω (i-j) ≤ |residue ω i - residue ω j| := by
  apply (round_le ((↑(i-j) : ℝ) * ω) (round (i*ω) - round (j*ω))).trans
  unfold residue
  rw [Int.cast_sub, Int.cast_sub, sub_mul]
  exact le_of_eq (congrArg abs (by ring))

theorem err_neg (ω : ℝ) (k : ℤ) : err ω (-k) = err ω k := by
  have aux : ∀ n : ℤ, err ω (-n) ≤ err ω n := by
    intro n
    apply (round_le ((↑(-n) : ℝ) * ω) (-round (n*ω))).trans
    rw [Int.cast_neg, Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]
    exact le_rfl
  exact le_antisymm (aux k) (by simpa only [neg_neg] using aux (-k))

theorem err_mul (ω : ℝ) (n k : ℤ) : err ω (n*k) ≤ |(n:ℝ)| * err ω k := by
  apply (round_le ((↑(n*k) : ℝ) * ω) (n * round (k*ω))).trans
  rw [Int.cast_mul, Int.cast_mul, mul_assoc, ← mul_sub, abs_mul]
  exact le_rfl

theorem symbol_residue (ω : ℝ) (k : ℤ) :
    symbol ω k = Complex.exp (Complex.I * ↑(2 * Real.pi * residue ω k)) - 1 := by
  rw [symbol, wave]
  congr 1
  have h : Complex.I * ↑(2 * Real.pi * residue ω k) =
      mode k * (ω : ℂ) - (round (k*ω) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    simp only [residue, mode, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_intCast, Complex.ofReal_ofNat]
    ring
  rw [h, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem chord_eq (ω : ℝ) (k : ℤ) :
    chord ω k = 2 * Real.sin (Real.pi * err ω k) := by
  rw [chord, symbol_residue, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    show 2 * Real.pi * residue ω k / 2 = Real.pi * residue ω k by ring]
  have hp := Real.pi_pos
  have hs : 0 ≤ Real.sin (Real.pi * err ω k) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp.le (err_nonneg ω k))
    exact mul_le_of_le_one_right hp.le ((err_half ω k).trans (by norm_num))
  rw [← abs_of_nonneg hs]
  unfold err
  rcases le_total 0 (residue ω k) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_neg]

theorem chord_lower (ω : ℝ) (k : ℤ) : 4 * err ω k ≤ chord ω k := by
  rw [chord_eq]
  have hp := Real.pi_pos
  have h := Real.mul_le_sin (mul_nonneg hp.le (err_nonneg ω k))
    (show Real.pi * err ω k ≤ Real.pi / 2 by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (err_half ω k) hp.le)
  rw [show 2 / Real.pi * (Real.pi * err ω k) = 2 * err ω k by field_simp] at h
  linarith

theorem chord_upper (ω : ℝ) (k : ℤ) : chord ω k ≤ 2 * Real.pi * err ω k := by
  rw [chord, symbol_residue]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : 0 < 2 * Real.pi), err]
  linarith

theorem chord_pos (hω : Irrational ω) (hk : k ≠ 0) : 0 < chord ω k :=
  (mul_pos (by norm_num : (0:ℝ) < 4) (err_pos hω hk)).trans_le (chord_lower ω k)

@[simp] theorem chord_neg (ω : ℝ) (k : ℤ) : chord ω (-k) = chord ω k := by
  rw [chord_eq, err_neg, ← chord_eq]

theorem chord_mul (ω : ℝ) (n : ℕ) (k : ℤ) :
    chord ω (n*k) ≤ (n:ℝ) * chord ω k := by
  induction n with
  | zero => simp [chord, symbol, wave, mode]
  | succ n ih =>
    have he : symbol ω (↑(n + 1) * k) =
        symbol ω (n*k) * wave k ω + symbol ω k := by
      simp only [symbol, Nat.cast_add, Nat.cast_one, add_mul, one_mul, wave_add]
      ring
    unfold chord at *
    rw [he, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul, wave_real, mul_one]
    exact add_le_add_left ih _

theorem chord_mono (hh : err ω i ≤ err ω j) : chord ω i ≤ chord ω j := by
  have hp := Real.pi_pos
  rw [chord_eq, chord_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · exact (by linarith : -(Real.pi/2) ≤ 0).trans (mul_nonneg hp.le (err_nonneg ω i))
  · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (err_half ω j) hp.le
  · exact mul_le_mul_of_nonneg_left hh hp.le

theorem determinant (ω : ℝ) (i j : ℤ) :
    |(i:ℝ)| * err ω j = |(j:ℝ)| * err ω i ∨
    1 ≤ |(i:ℝ)| * err ω j + |(j:ℝ)| * err ω i := by
  let m : ℤ := j * round (i*ω) - i * round (j*ω)
  have e : (i:ℝ) * residue ω j - (j:ℝ) * residue ω i = (m:ℝ) := by
    simp only [m, residue, Int.cast_sub, Int.cast_mul]
    ring
  unfold err
  rw [← abs_mul, ← abs_mul]
  by_cases h : m = 0
  · left
    rw [h, Int.cast_zero] at e
    rw [sub_eq_zero.mp e]
  right
  have hm : (1:ℝ) ≤ |(m:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |m| from Int.add_one_le_of_lt (abs_pos.mpr h))
  rw [← e] at hm
  exact hm.trans (abs_sub _ _)

end KAM.I.Strip
