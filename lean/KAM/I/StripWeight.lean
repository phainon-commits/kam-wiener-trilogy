import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Integer Fourier coefficients and the analytic Wiener norm. -/
noncomputable section
namespace KAM.I.Strip

abbrev Seq := ℤ → ℂ

def weight (ρ : ℝ) (k : ℤ) : ℝ := Real.exp (2 * Real.pi * ρ * |(k:ℝ)|)

def mass (ρ : ℝ) (f : Seq) (k : ℤ) : ℝ := weight ρ k * ‖f k‖

def Mem (ρ : ℝ) (f : Seq) : Prop := Summable (mass ρ f)

def size (ρ : ℝ) (f : Seq) : ℝ := ∑' k, mass ρ f k

variable {ρ σ : ℝ} {f g : Seq}

theorem weight_pos (ρ : ℝ) (k : ℤ) : 0 < weight ρ k := Real.exp_pos _

@[simp] theorem weight_zero (ρ : ℝ) : weight ρ 0 = 1 := by simp [weight]

@[simp] theorem weight_neg (ρ : ℝ) (k : ℤ) : weight ρ (-k) = weight ρ k := by simp [weight]

@[simp] theorem weight_real (k : ℤ) : weight 0 k = 1 := by simp [weight]

theorem weight_mono (h : σ ≤ ρ) (k : ℤ) : weight σ k ≤ weight ρ k :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (abs_nonneg _))

theorem weight_ge_one (h : 0 ≤ ρ) (k : ℤ) : 1 ≤ weight ρ k := by
  simpa using weight_mono h k

theorem weight_split (ρ σ : ℝ) (k : ℤ) : weight (ρ + σ) k = weight ρ k * weight σ k := by
  unfold weight
  rw [← Real.exp_add]
  congr 1
  ring

theorem weight_add (h : 0 ≤ ρ) (j k : ℤ) :
    weight ρ (j + k) ≤ weight ρ j * weight ρ k := by
  unfold weight
  rw [← Real.exp_add, Real.exp_le_exp, Int.cast_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

theorem mass_nonneg (ρ : ℝ) (f : Seq) (k : ℤ) : 0 ≤ mass ρ f k :=
  mul_nonneg (weight_pos _ _).le (norm_nonneg _)

theorem size_nonneg (ρ : ℝ) (f : Seq) : 0 ≤ size ρ f := tsum_nonneg (mass_nonneg _ _)

theorem Mem.summable (hf : Mem ρ f) : Summable (mass ρ f) := hf

theorem Mem.coeff (hf : Mem ρ f) (k : ℤ) : mass ρ f k ≤ size ρ f :=
  hf.summable.le_tsum k (fun j _ => mass_nonneg _ _ j)

theorem Mem.bound (hf : Mem ρ f) {C : ℝ}
    (hb : ∀ k, mass σ g k ≤ C * mass ρ f k) :
    Mem σ g ∧ size σ g ≤ C * size ρ f := by
  have hs := hf.summable.mul_left C
  have h := Summable.of_nonneg_of_le (mass_nonneg _ _) hb hs
  exact ⟨h, (h.tsum_le_tsum hb hs).trans_eq tsum_mul_left⟩

theorem Mem.restrict (hf : Mem ρ f) (h : σ ≤ ρ) :
    Mem σ f ∧ size σ f ≤ size ρ f := by
  have e (k) : mass σ f k ≤ 1 * mass ρ f k := by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (weight_mono h k) (norm_nonneg _)
  simpa using hf.bound e

theorem Mem.abs_summable (hf : Mem ρ f) (h : 0 ≤ ρ) : Summable fun k => ‖f k‖ := by
  have hs := (hf.restrict h).1.summable
  unfold mass at hs
  simpa using hs

theorem Mem.add (hf : Mem ρ f) (hg : Mem ρ g) :
    Mem ρ (f + g) ∧ size ρ (f + g) ≤ size ρ f + size ρ g := by
  have hs := hf.summable.add hg.summable
  have e (k) : mass ρ (f + g) k ≤ mass ρ f k + mass ρ g k := by
    simp only [mass, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos _ _).le
  have h := Summable.of_nonneg_of_le (mass_nonneg _ _) e hs
  exact ⟨h, (h.tsum_le_tsum e hs).trans_eq (hf.summable.tsum_add hg.summable)⟩

theorem Mem.scale (hf : Mem ρ f) (a : ℂ) :
    Mem ρ (a • f) ∧ size ρ (a • f) = ‖a‖ * size ρ f := by
  have he : mass ρ (a • f) = fun k => ‖a‖ * mass ρ f k := by
    funext k
    simp only [mass, Pi.smul_apply, norm_smul, mul_left_comm]
  unfold Mem size
  rw [he, tsum_mul_left]
  exact ⟨hf.summable.mul_left _, rfl⟩

theorem Mem.diagonal (hf : Mem ρ f) {m : Seq} {C : ℝ}
    (h : ∀ k, weight σ k * ‖m k‖ ≤ C * weight ρ k) :
    Mem σ (fun k => m k * f k) ∧ size σ (fun k => m k * f k) ≤ C * size ρ f := by
  apply hf.bound
  intro k
  unfold mass
  rw [norm_mul, ← mul_assoc, ← mul_assoc C]
  exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)

end KAM.I.Strip
