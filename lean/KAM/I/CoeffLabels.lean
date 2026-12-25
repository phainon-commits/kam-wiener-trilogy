import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace KAM.I.Coeff

section SquareZero
variable {R : Type*} [CommRing R]

/-- The marked-variable calculation in any coefficient ring with a square-zero
element. The exponent n−1 is interpreted in ℕ, including n=0. -/
theorem marked_pow (h t v : R) (hz : t*t=0) (n : ℕ) :
    (h+t*v)^n = h^n + t*(n : R)*h^(n-1)*v := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      have hzero : (t*v)*(t*((n: R)+1)*h^n*v) = 0 := by
        calc
          _ = (t*t)*(v*((n:R)+1)*h^n*v) := by ring
          _ = 0 := by simp [hz]
      rw [pow_succ (h+t*v), ih]
      simp only [Nat.succ_sub_one, Nat.cast_succ] at *
      rw [add_mul, mul_add, mul_add]
      rw [mul_comm (t*((n: R)+1)*h^n*v) (t*v), hzero]
      rw [pow_succ h (n+1), pow_succ h n]
      ring

/-- A finite coefficient expansion, valid in particular for formal
composition truncated in the nilpotent background labels. -/
def truncatedEval (a : ℕ → R) (N : ℕ) (h : R) : R :=
  ∑ n ∈ Finset.range N, a n*h^n

def truncatedDerivative (a : ℕ → R) (N : ℕ) (h : R) : R :=
  ∑ n ∈ Finset.range N, a n*(n : R)*h^(n-1)

theorem marked_eval (a : ℕ → R) (N : ℕ) (h t v : R) (hz : t*t=0) :
    truncatedEval a N (h+t*v) =
      truncatedEval a N h + t*v*truncatedDerivative a N h := by
  unfold truncatedEval truncatedDerivative
  simp only [marked_pow h t v hz, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- Exact marked-force expansion. The new source is evaluated at h, and the
Jacobi potential is the derivative of the unmarked source. -/
theorem one_label_extension (a b : ℕ → R) (N : ℕ) (h t v : R) (hz : t*t=0) :
    truncatedEval a N (h+t*v) + t*truncatedEval b N (h+t*v) =
      truncatedEval a N h + t*(truncatedDerivative a N h*v + truncatedEval b N h) := by
  rw [marked_eval a N h t v hz, marked_eval b N h t v hz]
  have hzero : t * (t*v*truncatedDerivative b N h) = 0 := by
    calc
      _ = (t*t)*(v*truncatedDerivative b N h) := by ring
      _ = 0 := by simp [hz]
  rw [mul_add, hzero, add_zero]
  ring

end SquareZero

end KAM.I.Coeff
