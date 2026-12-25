import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

namespace KAM.I.Coeff

namespace Laurent
variable {K : Type*} [CommRing K]

abbrev Modes (K : Type*) [CommRing K] := AddMonoidAlgebra K ℤ

/-- A Fourier multiplier maps every finite sequence to another finite
sequence with the same support bound. -/
noncomputable def multiplier (m : ℤ → K) : Modes K →ₗ[K] Modes K where
  toFun f := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset f.coeff.support (fun k => m k*f.coeff k) (by
      intro k hk
      exact Finsupp.mem_support_iff.mpr (fun h => hk (by simp [h]))))
  map_add' f g := by
    apply AddMonoidAlgebra.coeff_injective
    ext k
    simp [mul_add]
  map_smul' a f := by
    apply AddMonoidAlgebra.coeff_injective
    ext k
    simp [smul_eq_mul, mul_left_comm]

@[simp] theorem multiplier_coeff (m : ℤ → K) (f : Modes K) (k : ℤ) :
    (multiplier m f).coeff k = m k*f.coeff k := rfl

theorem multiplier_single (m : ℤ → K) (k : ℤ) (a : K) :
    multiplier m (AddMonoidAlgebra.single k a) =
      AddMonoidAlgebra.single k (m k*a) := by
  apply AddMonoidAlgebra.coeff_injective
  ext j
  by_cases h : j = k
  · subst j
    simp
  · simp [Finsupp.single_eq_of_ne h]

/-- Induction using arbitrary coefficients at a single Fourier mode. -/
theorem mode_induction (f : Modes K) {P : Modes K → Prop} (zero : P 0)
    (add : ∀ f g, P f → P g → P (f+g))
    (single : ∀ k a, P (AddMonoidAlgebra.single k a)) : P f := by
  exact AddMonoidAlgebra.induction_linear f zero add single

/-- Actual Laurent-product differentiation in the Fourier ring. -/
noncomputable def derivative (a : K) : Modes K →ₗ[K] Modes K :=
  multiplier (fun k => a*(k : K))

theorem derivative_product (a : K) (f g : Modes K) :
    derivative a (f*g) = derivative a f*g+f*derivative a g := by
  induction f using mode_induction with
  | zero => simp
  | add f1 f2 h1 h2 =>
    simp only [add_mul, map_add, h1, h2]
    ring
  | single k c =>
    induction g using mode_induction with
    | zero => simp
    | add g1 g2 h1 h2 =>
      simp only [mul_add, map_add, h1, h2]
      ring
    | single l d =>
      simp only [derivative, multiplier_single, AddMonoidAlgebra.single_mul_single]
      rw [← AddMonoidAlgebra.single_add]
      congr 1
      push_cast
      ring

def mean : Modes K →ₗ[K] K where
  toFun f := f.coeff 0
  map_add' f g := by simp
  map_smul' a f := by simp

@[simp] theorem mean_apply (f : Modes K) : mean f = f.coeff 0 := rfl

theorem mean_derivative (a : K) (f : Modes K) : mean (derivative a f) = 0 := by
  simp [derivative]

theorem derivative_one (a : K) : derivative a (1 : Modes K) = 0 := by
  change derivative a (AddMonoidAlgebra.single 0 1) = 0
  simp [derivative, multiplier_single]

end Laurent
end KAM.I.Coeff
