import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A common Banach model of the weighted Wiener spaces.
The stored coordinate at k is the *weighted* Fourier coefficient.
Thus every positive weight gives an isometric chart on the same complex
sequence space. The two inverse identities below specify the chart. -/

open scoped ComplexConjugate
noncomputable section
namespace KAM.I.Wiener

abbrev L1 := lp (fun _ : ℤ => ℂ) 1

def weight (r : ℝ) (k : ℤ) : ℝ := max 1 |(k:ℝ)| ^ r

theorem weight_pos (r : ℝ) (k : ℤ) : 0 < weight r k :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _

theorem weight_neg (r : ℝ) (k : ℤ) : weight r (-k) = weight r k := by
  simp [weight]

theorem weight_of_nat {q : ℕ} (hq : 0 < q) (r : ℝ) : weight r q = (q:ℝ)^r := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  simp [weight, abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q), max_eq_right hq']

theorem weight_ge_one {r : ℝ} (hr : 0 ≤ r) (k : ℤ) : 1 ≤ weight r k :=
  Real.one_le_rpow (le_max_left _ _) hr

def coeff (W : ℤ → ℝ) (a : L1) (k : ℤ) : ℂ := a k / (W k : ℂ)

def Mem (W : ℤ → ℝ) (f : ℤ → ℂ) : Prop := Summable fun k => W k * ‖f k‖

def size (W : ℤ → ℝ) (f : ℤ → ℂ) : ℝ := ∑' k, W k * ‖f k‖

variable {W : ℤ → ℝ} {f : ℤ → ℂ}

theorem summable (a : L1) : Summable (fun k => ‖a k‖) := by
  have h := Memℓp.summable (p := 1) (by simp) (lp.memℓp a)
  simpa using h

theorem norm_eq (a : L1) : ‖a‖ = ∑' k, ‖a k‖ := by
  simpa using lp.norm_rpow_eq_tsum (p := 1) (by simp) a

theorem norm_apply_le (a : L1) (k : ℤ) : ‖a k‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm one_ne_zero a k

theorem mul_coeff (hw : ∀ k, 0 < W k) (a : L1) (k : ℤ) : (W k:ℂ) * coeff W a k = a k := by
  have hk : (W k:ℂ) ≠ 0 := by exact_mod_cast (hw k).ne'
  exact mul_div_cancel₀ _ hk

theorem mul_norm_coeff (hw : ∀ k, 0 < W k) (a : L1) (k : ℤ) :
    W k * ‖coeff W a k‖ = ‖a k‖ := by
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw k)] using
    congrArg norm (mul_coeff hw a k)

theorem mem_coeff (hw : ∀ k, 0 < W k) (a : L1) : Mem W (coeff W a) := by
  unfold Mem
  simp_rw [mul_norm_coeff hw]
  exact summable a

theorem size_coeff (hw : ∀ k, 0 < W k) (a : L1) : size W (coeff W a) = ‖a‖ := by
  unfold size
  simp_rw [mul_norm_coeff hw, norm_eq a]

def pack (hw : ∀ k, 0 < W k) (hf : Mem W f) : L1 :=
  ⟨fun k => (W k:ℂ) * f k, by
    apply memℓp_gen
    simpa [Mem, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw _)] using hf⟩

theorem coeff_pack (hw : ∀ k, 0 < W k) (hf : Mem W f) : coeff W (pack hw hf) = f := by
  funext k
  have hk : (W k:ℂ) ≠ 0 := by exact_mod_cast (hw k).ne'
  change (W k:ℂ) * f k / (W k:ℂ) = f k
  exact mul_div_cancel_left₀ _ hk

theorem pack_coeff (hw : ∀ k, 0 < W k) (a : L1) : pack hw (mem_coeff hw a) = a := by
  apply lp.ext
  exact funext (mul_coeff hw a)

theorem norm_pack (hw : ∀ k, 0 < W k) (hf : Mem W f) : ‖pack hw hf‖ = size W f := by
  rw [← size_coeff hw, coeff_pack]

theorem coeff_ext (hw : ∀ k, 0 < W k) {a b : L1} (he : coeff W a = coeff W b) : a = b := by
  apply lp.ext
  funext k
  rw [← mul_coeff hw a k, ← mul_coeff hw b k, he]

theorem norm_sub (hw : ∀ k, 0 < W k) (a b : L1) :
    ‖a - b‖ = size W (coeff W a - coeff W b) := by
  rw [← size_coeff hw]
  congr 1
  funext k
  simp [coeff, sub_div]

/-- The real, zero-mean subspace. Reflection is imposed on the stored
coordinates. Evenness of W transfers it to the unweighted coefficients. -/
def X : Submodule ℝ L1 where
  carrier := {a | a 0 = 0 ∧ ∀ k, a (-k) = conj (a k)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a 0 = 0 ∧ ∀ k, a (-k) = conj (a k) at ha
    change b 0 = 0 ∧ ∀ k, b (-k) = conj (b k) at hb
    simp [ha.1, hb.1, ha.2, hb.2]
  smul_mem' := by
    intro c a ha
    change a 0 = 0 ∧ ∀ k, a (-k) = conj (a k) at ha
    simp [lp.coeFn_smul, ha.1, ha.2, Complex.real_smul]

theorem coeff_real (r : ℝ) (a : X) :
    coeff (weight r) a 0 = 0 ∧ ∀ k, coeff (weight r) a (-k) = conj (coeff (weight r) a k) := by
  simp [coeff, a.property.1, a.property.2, weight_neg]

end KAM.I.Wiener
