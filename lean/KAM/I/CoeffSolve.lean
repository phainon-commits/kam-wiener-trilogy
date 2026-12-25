import KAM.I.CoeffInverse
import Mathlib.Tactic.Ring

namespace KAM.I.Coeff

section
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- Exact solution of the marked Jacobi equation with zero mean, once the
pointwise Jacobi factorization and the elementary difference identities
have been established in the coefficient ring. -/
theorem solve_marked_Jacobi (M : R →ₗ[K] K) (J Bplus Bminus Iplus Iminus : R →ₗ[K] R)
    (Pplus : ∀ f, Bplus (Iplus f) = project M f)
    (Pminus : ∀ f, Bminus (Iminus f) = project M f)
    (Cplus : ∀ c : K, Bplus (algebraMap K R c) = 0)
    (Cminus : ∀ c : K, Bminus (algebraMap K R c) = 0)
    (h hInv g a aInv : R) (aMeanInv : K)
    (ha : a * aInv = 1) (hma : aMeanInv * M aInv = 1) (hh : M h = 1)
    (hi : hInv*h = 1) (hg : M (h*g) = 0)
    (factor : ∀ w, h*J (h*w) = Bminus (a*Bplus w)) :
    ∃ v, M v = 0 ∧ J v = g := by
  obtain ⟨hm, he⟩ := two_inverse_flux M Bplus Bminus Iplus Iminus
    Pplus Pminus Cplus Cminus h g a aInv aMeanInv ha hma hh
  let z := Iminus (h*g)
  let c := -(M (aInv*z)*aMeanInv)
  let w0 := Iplus (aInv*(z+algebraMap K R c))
  let w := w0-algebraMap K R (M (h*w0))
  change M (h*w) = 0 at hm
  change Bminus (a*Bplus w) = project M (h*g) at he
  have hj : h*J (h*w) = h*g := by
    rw [factor, he]
    simp [project, hg]
  refine ⟨h*w, hm, ?_⟩
  have hd := congrArg (fun x => hInv*x) hj
  simpa only [← mul_assoc, hi, one_mul] using hd

/-- The normalized kernel is trivial. The hypotheses on Bplus and Bminus
state only that each first difference has constants as its kernel. -/
theorem zero_mean_Jacobi_kernel (M : R →ₗ[K] K) (J Bplus Bminus : R →ₗ[K] R)
    (Kplus : ∀ f, Bplus f = 0 → ∃ c : K, f = algebraMap K R c)
    (Kminus : ∀ f, Bminus f = 0 → ∃ c : K, f = algebraMap K R c)
    (mean_plus : ∀ f, M (Bplus f) = 0)
    (h hInv a aInv : R) (aMeanInv : K)
    (ha : aInv*a = 1) (hma : aMeanInv*M aInv = 1) (hh : M h = 1)
    (hi : h*hInv = 1)
    (factor : ∀ w, h*J (h*w) = Bminus (a*Bplus w))
    (v : R) (hv : J v = 0) (hm : M v = 0) :
    v = 0 := by
  let w := hInv*v
  have hvw : h*w = v := by rw [show w = hInv*v from rfl, ← mul_assoc, hi, one_mul]
  have hf := factor w
  rw [hvw, hv, mul_zero] at hf
  obtain ⟨c, hc⟩ := Kminus (a*Bplus w) hf.symm
  have hb : Bplus w = c • aInv := by
    calc
      _ = aInv*(a*Bplus w) := by rw [← mul_assoc, ha, one_mul]
      _ = _ := by rw [hc, Algebra.smul_def, mul_comm]
  have he := mean_plus w
  rw [hb, map_smul, smul_eq_mul] at he
  have hc0 : c = 0 := by
    calc
      c = (c*M aInv)*aMeanInv := by rw [mul_assoc, mul_comm (M aInv), hma, mul_one]
      _ = 0 := by rw [he, zero_mul]
  obtain ⟨d, hd⟩ := Kplus w (by simp [hb, hc0])
  have dv : v = d • h := by rw [← hvw, hd, Algebra.smul_def, mul_comm]
  rw [dv, map_smul, hh, smul_eq_mul, mul_one] at hm
  simp [dv, hm]

end
end KAM.I.Coeff
