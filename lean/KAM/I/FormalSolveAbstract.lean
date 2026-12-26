import KAM.I.CoeffSolve

namespace KAM.I.Coeff

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

def normalizedMarkedVector (M : R →ₗ[K] K)
    (Iplus Iminus : R →ₗ[K] R) (aInv : R) (aMeanInv : K) (h g : R) : R :=
  let z := Iminus (h*g)
  let c := -(M (aInv*z)*aMeanInv)
  let w := Iplus (aInv*(z+algebraMap K R c))
  h*(w-algebraMap K R (M (h*w)))

/-- The specific two-inverse expression, rather than just an existence
witness, is the normalized marked response. -/
theorem normalizedMarkedVector_spec (M : R →ₗ[K] K) (J Bplus Bminus Iplus Iminus : R →ₗ[K] R)
    (Pplus : ∀ f, Bplus (Iplus f) = project M f)
    (Pminus : ∀ f, Bminus (Iminus f) = project M f)
    (Cplus : ∀ c : K, Bplus (algebraMap K R c) = 0)
    (Cminus : ∀ c : K, Bminus (algebraMap K R c) = 0)
    (h hInv g a aInv : R) (aMeanInv : K)
    (ha : a*aInv=1) (hma : aMeanInv*M aInv=1) (hh : M h=1)
    (hi : hInv*h=1) (hg : M (h*g)=0)
    (factor : ∀ w, h*J (h*w) = Bminus (a*Bplus w)) :
    let v := normalizedMarkedVector M Iplus Iminus aInv aMeanInv h g
    M v=0 ∧ J v=g := by
  obtain ⟨hm,he⟩ := two_inverse_flux M Bplus Bminus Iplus Iminus
    Pplus Pminus Cplus Cminus h g a aInv aMeanInv ha hma hh
  let z := Iminus (h*g)
  let c := -(M (aInv*z)*aMeanInv)
  let w₀ := Iplus (aInv*(z+algebraMap K R c))
  let w := w₀-algebraMap K R (M (h*w₀))
  change M (h*w)=0 at hm
  change Bminus (a*Bplus w) = project M (h*g) at he
  change M (h*w)=0 ∧ J (h*w)=g
  have hj := factor w
  have hp : project M (h*g)=h*g := by simp [project,hg]
  rw [he,hp] at hj
  have hd := congrArg (fun q => hInv*q) hj
  exact ⟨hm, by simpa only [← mul_assoc, hi, one_mul] using hd⟩

end KAM.I.Coeff

