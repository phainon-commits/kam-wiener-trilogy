import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.FieldSimp

namespace KAM.I.Coeff

/-- Linear Fourier multipliers on coefficient sequences. These preserve
finite support: each output zero follows from the corresponding input zero. -/
def diagonal (m : ℤ → ℂ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun f k := m k*f k
  map_add' f g := by funext k; simp [mul_add]
  map_smul' x f := by
    funext k
    change m k*(x*f k) = x*(m k*f k)
    rw [mul_left_comm]

@[simp] theorem diagonal_apply (m f : ℤ → ℂ) (k : ℤ) :
    diagonal m f k = m k*f k := rfl

theorem diagonal_zero (m f : ℤ → ℂ) (k : ℤ) (h : f k = 0) :
    diagonal m f k = 0 := by simp [h]

/-- Mean-zero projection and inverse of an individual multiplier. -/
def removeMean (f : ℤ → ℂ) (k : ℤ) : ℂ := if k = 0 then 0 else f k

noncomputable def invertOffZero (m : ℤ → ℂ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) :=
  diagonal (fun k => if k = 0 then 0 else (m k)⁻¹)

theorem diagonal_invertOffZero (m : ℤ → ℂ)
    (hm : ∀ k ≠ 0, m k ≠ 0) (f : ℤ → ℂ) :
    diagonal m (invertOffZero m f) = removeMean f := by
  funext k
  by_cases hk : k = 0
  · simp [invertOffZero, removeMean, hk]
  · simp only [invertOffZero, diagonal_apply, removeMean, if_neg hk]
    rw [← mul_assoc, mul_inv_cancel₀ (hm k hk), one_mul]

noncomputable def positiveSymbol (z : ℂ) (k : ℤ) : ℂ := z^k-1

noncomputable def negativeSymbol (z : ℂ) (k : ℤ) : ℂ := 1-z^(-k)

theorem positive_nonzero (z : ℂ) (nz : ∀ k : ℤ, k ≠ 0 → z^k ≠ 1) :
    ∀ k ≠ 0, positiveSymbol z k ≠ 0 :=
  fun k hk => sub_ne_zero.mpr (nz k hk)

theorem negative_nonzero (z : ℂ) (nz : ∀ k : ℤ, k ≠ 0 → z^k ≠ 1) :
    ∀ k ≠ 0, negativeSymbol z k ≠ 0 :=
  fun k hk => sub_ne_zero.mpr (Ne.symm (nz (-k) (neg_ne_zero.mpr hk)))

/-- The mean of a differentiated periodic Fourier series is zero. -/
theorem derivative_mean_zero (f : ℤ → ℂ) (a : ℂ) :
    diagonal (fun k => a*(k : ℂ)) f 0 = 0 := by simp

end KAM.I.Coeff
