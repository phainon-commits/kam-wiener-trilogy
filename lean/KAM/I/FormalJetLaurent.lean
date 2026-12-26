import KAM.I.CoeffJet
import KAM.I.CoeffLaurent
import Mathlib.RingTheory.Nilpotent.Basic

namespace KAM.I.Coeff.Laurent

variable {K : Type*} [CommRing K]

/-- Apply a scalar ring homomorphism to all finitely supported coefficients. -/
noncomputable abbrev scalarMap {L : Type*} [CommRing L] (φ : K →+* L) : Modes K →+* Modes L :=
  AddMonoidAlgebra.mapRingHom ℤ φ

@[simp] theorem scalarMap_coeff {L : Type*} [CommRing L] (φ : K →+* L)
    (f : Modes K) (k : ℤ) : (scalarMap φ f).coeff k = φ (f.coeff k) := by
  simp [scalarMap, AddMonoidAlgebra.mapRingHom]

/-- The scalar body map on the iterated square-zero ring. -/
def bodyScalar {R : Type*} [CommRing R] : (n : ℕ) → Jet R n →+* R
  | 0 => RingHom.id R
  | n+1 =>
    (bodyScalar n).comp
      (TrivSqZeroExt.fstHom (Jet R n) (Jet R n) (Jet R n)).toRingHom
theorem bodyScalar_apply {R : Type*} [CommRing R] (n : ℕ) (x : Jet R n) :
    bodyScalar n x = constantPart n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let y : TrivSqZeroExt (Jet R n) (Jet R n) := x
    change bodyScalar n y.fst = constantPart n y.fst
    exact ih y.fst

/-- Projection to the unlabelled Fourier body. -/
noncomputable abbrev body {R : Type*} [CommRing R] (n : ℕ) : Modes (Jet R n) →+* Modes R :=
  scalarMap (bodyScalar n)

/-- Ring-theoretic embedding of earlier coefficients through one label. -/
def embedScalar {R : Type*} [CommRing R] : (n : ℕ) → R →+* Jet R n
  | 0 => RingHom.id R
  | n+1 => (TrivSqZeroExt.inlHom (Jet R n) (Jet R n)).comp (embedScalar n)
theorem bodyScalar_embedScalar {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    bodyScalar n (embedScalar n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bodyScalar n (embedScalar n x) = x
    exact ih

/-- A Laurent polynomial of zero scalar body is nilpotent. We only need
finite nilpotence, as opposed to the best possible number of powers. -/
theorem nilpotent_body_zero {R : Type*} [CommRing R] (n : ℕ)
    (f : Modes (Jet R n)) (hf : body n f = 0) : IsNilpotent f := by
  classical
  have hzero (k : ℤ) : constantPart n (f.coeff k) = 0 := by
    have he := congrArg (fun v : Modes R => v.coeff k) hf
    simpa only [scalarMap_coeff, bodyScalar_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] using he
  have hne (k : ℤ) : IsNilpotent (AddMonoidAlgebra.single k (f.coeff k) : Modes (Jet R n)) := by
    have hz : IsNilpotent (f.coeff k) :=
      ⟨_, pow_eq_zero_of_constantPart_zero n _ (hzero k)⟩
    have hw : IsNilpotent (algebraMap (Jet R n) (Modes (Jet R n)) (f.coeff k)) :=
      hz.map (algebraMap _ _)
    have hm : AddMonoidAlgebra.single k (f.coeff k) =
        algebraMap (Jet R n) (Modes (Jet R n)) (f.coeff k) * AddMonoidAlgebra.single k 1 := by
      change _ = AddMonoidAlgebra.single 0 (f.coeff k) * AddMonoidAlgebra.single k (1 : Jet R n)
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hm]
    exact (Commute.all _ _).isNilpotent_mul_right hw
  have hsum : (∑ k ∈ f.coeff.support, AddMonoidAlgebra.single k (f.coeff k)) = f := by
    exact AddMonoidAlgebra.sum_coeff_single f
  rw [← hsum]
  exact isNilpotent_sum (fun k _ => hne k)

/-- A Laurent series with unit body equal to one has a formal inverse. -/
theorem isUnit_body_one {R : Type*} [CommRing R] (n : ℕ)
    (f : Modes (Jet R n)) (hf : body n f = 1) : IsUnit f := by
  have hn : IsNilpotent (f-1) := nilpotent_body_zero n _ (by simp [hf])
  have he : 1 + (f-1) = f := by ring
  simpa only [he] using hn.isUnit_one_add

end KAM.I.Coeff.Laurent

