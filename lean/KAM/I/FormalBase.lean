import KAM.I.FormalJetLaurent
import KAM.I.FormalJacobi
import KAM.I.CoeffMean
import Mathlib.Data.Complex.Basic

namespace KAM.I.Coeff.Laurent

variable {K L : Type*} [CommRing K] [CommRing L]

def Character.map (z : Character K) (φ : K →+* L) : Character L where
  phase k := φ (z.phase k)
  zero := by rw [z.zero, map_one]
  add k l := by rw [z.add, map_mul]

def unitCharacter (z : Kˣ) : Character K where
  phase k := ↑(z^k)
  zero := by simp
  add k l := by simp [zpow_add]

theorem scalarMap_multiplier (φ : K →+* L) (m : ℤ → K) (u : Modes K) :
    scalarMap φ (multiplier m u) =
      multiplier (fun k => φ (m k)) (scalarMap φ u) := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  simp only [scalarMap_coeff, multiplier_coeff, map_mul]

theorem scalarMap_single (φ : K →+* L) (k : ℤ) (b : K) :
    scalarMap φ (AddMonoidAlgebra.single k b) = AddMonoidAlgebra.single k (φ b) := by
  apply AddMonoidAlgebra.coeff_injective
  ext l
  rw [scalarMap_coeff,AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single]
  by_cases h : l = k
  · subst l
    rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne h,map_zero]
theorem scalarMap_derivative (φ : K →+* L) (a : K) (u : Modes K) :
    scalarMap φ (derivative a u) = derivative (φ a) (scalarMap φ u) := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  simp [derivative]

theorem scalarMap_shift (φ : K →+* L) (z : Character K) (u : Modes K) :
    scalarMap φ (z.shift u) = (z.map φ).shift (scalarMap φ u) :=
  scalarMap_multiplier φ z.phase u

theorem scalarMap_delta (φ : K →+* L) (z : Character K) (u : Modes K) :
    scalarMap φ (z.delta u) = (z.map φ).delta (scalarMap φ u) := by
  simp only [Character.delta_apply, map_sub, map_add, map_mul, map_ofNat, scalarMap_shift]
  rfl

/-- The genuine exponential coefficients over the scalar field, lifted
unchanged into any target coefficient algebra. -/
noncomputable def expCoefficients (φ : ℂ →+* K) (μ : ℂ) (n : ℕ) : K :=
  φ (μ^n / (n.factorial : ℂ))

theorem expCoefficients_recurrence (φ : ℂ →+* K) (μ : ℂ) (n : ℕ) :
    expCoefficients φ μ (n+1)*(n+1 : K) = φ μ*expCoefficients φ μ n := by
  have h := congrArg φ (exp_coeff_succ μ n)
  simpa only [expCoefficients, map_mul, map_add, map_natCast, map_one] using h

/-- The Fourier primitives are the actual inverse eigenvalues at nonzero
rows, lifted from complex scalars to the chosen jet coefficient ring. -/
theorem unit_forward_inverse (φ : ℂ →+* K) (z : ℂˣ)
    (h : ∀ k : ℤ, k ≠ 0 → (↑(z^k) : ℂ) ≠ 1) :
    ∀ k ≠ 0, (((unitCharacter z).map φ).phase k-1) *
      φ ((((z^k : ℂˣ) : ℂ)-1)⁻¹) = 1 := by
  intro k hk
  unfold Character.map unitCharacter
  rw [← map_one φ, ← map_sub, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (h k hk)), map_one]

theorem unit_backward_inverse (φ : ℂ →+* K) (z : ℂˣ)
    (h : ∀ k : ℤ, k ≠ 0 → (↑(z^k) : ℂ) ≠ 1) :
    ∀ k ≠ 0, (1-((unitCharacter z).map φ).phase (-k)) *
      φ ((1-((z^(-k) : ℂˣ) : ℂ))⁻¹) = 1 := by
  intro k hk
  unfold Character.map unitCharacter
  rw [← map_one φ, ← map_sub, ← map_mul,
    mul_inv_cancel₀ (sub_ne_zero.mpr (h (-k) (neg_ne_zero.mpr hk)).symm), map_one]

end KAM.I.Coeff.Laurent

