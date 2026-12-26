import KAM.I.CoeffLaurent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace KAM.I.Coeff

section
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- An exponential truncated in formal powers, with its coefficients in
the jet's scalar ring. -/
def jetExp (c : ℕ → K) (N : ℕ) (u : R) : R :=
  ∑ n ∈ Finset.range N, algebraMap K R (c n) * u^n

theorem jetExp_stable (c : ℕ → K) (N : ℕ) (u : R) (hn : u^N=0) :
    jetExp c (N+1) u = jetExp c N u := by
  simp [jetExp, Finset.sum_range_succ, hn]

/-- Derivation of the finite power series. The exponential recurrence is
stated over the scalars so it survives adjoining nilpotent labels. -/
theorem jetExp_derivative (D : R →ₗ[K] R) (D1 : D 1 = 0)
    (prod : ∀ x y, D (x*y)=D x*y+x*D y)
    (c : ℕ → K) (μ : K) (hc : ∀ n, c (n+1)*(n+1 : K)=μ*c n)
    (N : ℕ) (u : R) :
    D (jetExp c (N+1) u) = algebraMap K R μ * D u * jetExp c N u := by
  have dscalar (k : K) : D (algebraMap K R k) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, D1, smul_zero]
  have dpow (n : ℕ) : D (u^n) = (n : R)*u^(n-1)*D u := by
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
  unfold jetExp
  rw [map_sum, Finset.sum_range_succ', Finset.mul_sum]
  simp only [prod, dscalar, zero_mul, zero_add, pow_zero, D1, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro n _
  rw [dpow, Nat.succ_sub_one]
  have hh := congrArg (algebraMap K R) (hc n)
  simp only [map_mul, map_add, map_natCast, map_one] at hh
  calc
    _ = (algebraMap K R (c (n+1))*(n+1 : R))*u^n*D u := by
      push_cast
      ring
    _ = _ := by rw [hh]; ring

/-- Mean compatibility holds in the jet coefficient ring even though that
ring is not itself a field. The marked Fourier eigenvalue is a unit. -/
theorem jet_marked_mean_zero
    (D : R →ₗ[K] R) (M : R →ₗ[K] K) (D1 : D 1 = 0)
    (prod : ∀ x y, D (x*y)=D x*y+x*D y) (MD : ∀ x, M (D x)=0)
    (c : ℕ → K) (μ ν : K) (hμ : ν*μ=1)
    (hc : ∀ n, c (n+1)*(n+1 : K)=μ*c n)
    (e u : R) (he : D e = algebraMap K R μ*e)
    (N : ℕ) (hn : u^N=0) :
    M ((1+D u)*(e*jetExp c N u)) = 0 := by
  have h := MD (e*jetExp c (N+1) u)
  rw [prod, he, jetExp_derivative D D1 prod c μ hc, jetExp_stable c N u hn] at h
  have id : algebraMap K R μ*e*jetExp c N u +
      e*(algebraMap K R μ*D u*jetExp c N u) =
      μ • ((1+D u)*(e*jetExp c N u)) := by
    rw [Algebra.smul_def]
    ring
  rw [id, map_smul, smul_eq_mul] at h
  have hh := congrArg (fun v => ν*v) h
  simpa only [← mul_assoc, hμ, one_mul, mul_zero] using hh

end
end KAM.I.Coeff

