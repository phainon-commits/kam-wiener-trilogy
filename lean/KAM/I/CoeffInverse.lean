import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring

namespace KAM.I.Coeff

section
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- Projection to mean zero. -/
def project (M : R →ₗ[K] K) (f : R) : R := f - algebraMap K R (M f)

/-- The scalar correction in the second inversion is forced by the
mean-zero solvability condition. -/
theorem corrected_source_mean_zero (M : R →ₗ[K] K) (aInv z : R) (aMeanInv : K)
    (hm : aMeanInv * M aInv = 1) :
    M (aInv * (z + algebraMap K R (-(M (aInv*z)*aMeanInv)))) = 0 := by
  rw [mul_add, map_add, mul_comm aInv (algebraMap K R (-(M (aInv*z)*aMeanInv))), ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [neg_mul, mul_assoc, hm, mul_one, add_neg_cancel]

/-- The normalization constant makes the final output mean zero. -/
theorem corrected_output_mean_zero (M : R →ₗ[K] K) (h w0 : R) (hm : M h = 1) :
    M (h * (w0-algebraMap K R (M (h*w0)))) = 0 := by
  rw [mul_sub, map_sub, mul_comm h (algebraMap K R (M (h*w0))), ← Algebra.smul_def, map_smul, smul_eq_mul, hm]
  ring

/-- Abstract two-inverse computation. The assumptions are the individual
difference and Fourier-projection identities on constants and nonzero modes.
No solvability or invertibility for the composite Jacobi operator is assumed. -/
theorem two_inverse_flux (M : R →ₗ[K] K) (Bplus Bminus Iplus Iminus : R →ₗ[K] R)
    (Pplus : ∀ f, Bplus (Iplus f) = project M f)
    (Pminus : ∀ f, Bminus (Iminus f) = project M f)
    (Cplus : ∀ c : K, Bplus (algebraMap K R c) = 0)
    (Cminus : ∀ c : K, Bminus (algebraMap K R c) = 0)
    (h g a aInv : R) (aMeanInv : K) (ha : a * aInv = 1) (hm : aMeanInv * M aInv = 1) (hh : M h = 1) :
    let z := Iminus (h*g)
    let c := -(M (aInv*z)*aMeanInv)
    let w0 := Iplus (aInv*(z+algebraMap K R c))
    let w := w0-algebraMap K R (M (h*w0))
    M (h*w) = 0 ∧ Bminus (a*Bplus w) = project M (h*g) := by
  dsimp only
  let z := Iminus (h*g)
  let c := -(M (aInv*z)*aMeanInv)
  let y := aInv*(z+algebraMap K R c)
  change M (h*(Iplus y-algebraMap K R (M (h*Iplus y)))) = 0 ∧
    Bminus (a * Bplus (Iplus y-algebraMap K R (M (h*Iplus y)))) = project M (h*g)
  have hy : M y = 0 := corrected_source_mean_zero M aInv z aMeanInv hm
  constructor
  · exact corrected_output_mean_zero M h (Iplus y) hh
  · rw [map_sub, Cplus, sub_zero, Pplus]
    have hproj : project M y = y := by simp [project, hy]
    rw [hproj]
    dsimp only [y]
    rw [← mul_assoc, ha, one_mul, map_add, Cminus, add_zero]
    exact Pminus _

end
end KAM.I.Coeff
