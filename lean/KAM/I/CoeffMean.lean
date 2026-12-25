import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace KAM.I.Coeff

section
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

def finiteExp (μ : K) (N : ℕ) (u : R) : R :=
  ∑ n ∈ Finset.range N, algebraMap K R (μ^n/(n.factorial : K)) * u^n

theorem deriv_constant (D : R →ₗ[K] R) (D1 : D 1 = 0) (a : K) :
    D (algebraMap K R a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, D1, smul_zero]

theorem deriv_power (D : R →ₗ[K] R) (D1 : D 1 = 0)
    (prod : ∀ x y, D (x*y) = D x*y+x*D y) (u : R) (n : ℕ) :
    D (u^n) = (n : R)*u^(n-1)*D u := by
  cases n with
  | zero => simpa using D1
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ u (n+1), prod, ih]
      simp only [Nat.cast_succ, Nat.succ_sub_one]
      rw [pow_succ u n]
      ring

variable [CharZero K]

theorem exp_coeff_succ (μ : K) (n : ℕ) :
    (μ^(n+1)/(Nat.factorial (n+1) : K))*(n+1 : K) =
      μ*(μ^n/(n.factorial : K)) := by
  have hn : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hs : (n+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

theorem deriv_finiteExp (D : R →ₗ[K] R) (D1 : D 1 = 0)
    (prod : ∀ x y, D (x*y) = D x*y+x*D y) (μ : K) (u : R) (N : ℕ) :
    D (finiteExp μ (N+1) u) = algebraMap K R μ * D u * finiteExp μ N u := by
  unfold finiteExp
  rw [map_sum, Finset.sum_range_succ', Finset.mul_sum]
  simp only [prod, deriv_constant D D1, zero_mul, zero_add, pow_zero, D1, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro n _
  rw [deriv_power D D1 prod, Nat.succ_sub_one]
  have hc := congrArg (algebraMap K R) (exp_coeff_succ μ n)
  simp only [map_mul, map_add, map_natCast, map_one] at hc
  calc
    _ = (algebraMap K R (μ^(n+1)/(Nat.factorial (n+1) : K))*(n+1 : R))*u^n*D u := by
      push_cast
      ring
    _ = _ := by rw [hc]; ring

omit [CharZero K] in theorem finiteExp_stable_of_nilpotent (μ : K) (u : R) (N : ℕ) (hn : u^N = 0) :
    finiteExp μ (N+1) u = finiteExp μ N u := by
  simp [finiteExp, Finset.sum_range_succ, hn]

/-- Mean compatibility for the marked Fourier source. The derivative has
zero mean, e is a Fourier eigenmode, and the background displacement is
nilpotent to the formal truncation order. -/
theorem marked_exponential_mean_zero
    (D : R →ₗ[K] R) (M : R →ₗ[K] K) (D1 : D 1 = 0)
    (prod : ∀ x y, D (x*y) = D x*y+x*D y) (M0 : ∀ x, M (D x) = 0)
    (μ : K) (hμ : μ ≠ 0) (e u : R) (he : D e = algebraMap K R μ*e)
    (N : ℕ) (hn : u^N = 0) :
    M ((1+D u) * (e * finiteExp μ N u)) = 0 := by
  have h := M0 (e * finiteExp μ (N+1) u)
  rw [prod, he, deriv_finiteExp D D1 prod,
    finiteExp_stable_of_nilpotent μ u N hn] at h
  have id : algebraMap K R μ*e*finiteExp μ N u +
      e*(algebraMap K R μ*D u*finiteExp μ N u) =
      μ • ((1+D u)*(e*finiteExp μ N u)) := by
    rw [Algebra.smul_def]
    ring
  rw [id, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hμ

end
end KAM.I.Coeff
