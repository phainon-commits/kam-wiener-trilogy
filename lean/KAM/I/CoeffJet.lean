import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.Ring

namespace KAM.I.Coeff

/-- Iterated trivial square-zero extension. One stage adjoins one new
independent marked variable to the existing coefficient ring. -/
def Jet (R : Type*) : ℕ → Type _
  | 0 => R
  | n+1 => TrivSqZeroExt (Jet R n) (Jet R n)

instance jetCommRing {R : Type*} [CommRing R] (n : ℕ) : CommRing (Jet R n) := by
  induction n with
  | zero => exact ‹CommRing R›
  | succ n ih =>
    letI : CommRing (Jet R n) := ih
    change CommRing (TrivSqZeroExt (Jet R n) (Jet R n))
    infer_instance

/-- Adjoining a label decomposes the new ring into an unmarked component
and a marked component. Multiplying marked components gives zero. -/
theorem marked_product_components {R : Type*} [CommRing R] (n : ℕ)
    (a b : TrivSqZeroExt (Jet R n) (Jet R n)) :
    (a*b).fst = a.fst*b.fst ∧
      (a*b).snd = a.fst*b.snd + a.snd*b.fst := by
  constructor
  · rfl
  · simp [TrivSqZeroExt.snd_mul, mul_comm]

theorem independent_label_square_zero {R : Type*} [CommRing R] (n : ℕ)
    (u : Jet R n) :
    (TrivSqZeroExt.inr u : TrivSqZeroExt (Jet R n) (Jet R n)) *
      TrivSqZeroExt.inr u = 0 :=
  TrivSqZeroExt.inr_mul_inr (Jet R n) u u

/-- Older coefficients inject unchanged at every stage. The new mixed
coefficient, gotten by multiplying an old component by the new label,
retains the old component. -/
theorem old_and_new_components {R : Type*} [CommRing R] (n : ℕ)
    (u : Jet R n) :
    (TrivSqZeroExt.inl u : TrivSqZeroExt (Jet R n) (Jet R n)).fst = u ∧
      ((TrivSqZeroExt.inl u : TrivSqZeroExt (Jet R n) (Jet R n)) *
        TrivSqZeroExt.inr 1).snd = u := by
  constructor
  · rfl
  · simp [TrivSqZeroExt.snd_mul]


/-- The coefficient indexed by the empty set of labels. -/
def constantPart {R : Type*} : (n : ℕ) → Jet R n → R
  | 0, x => x
  | n+1, x => constantPart n (TrivSqZeroExt.fst x)

/-- A reciprocal exists whenever the constant term is a unit. This allows
the two scalar corrections and the reciprocal slope product in formal jets. -/
theorem isUnit_iff_constantPart {R : Type*} [CommRing R] (n : ℕ) (x : Jet R n) :
    IsUnit x ↔ IsUnit (constantPart n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let y : TrivSqZeroExt (Jet R n) (Jet R n) := x
    change IsUnit y ↔ IsUnit (constantPart n y.fst)
    exact (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := y)).trans (ih y.fst)

/-- Each bit chooses the marked or unmarked component at a distinct stage. -/
def component {R : Type*} : (n : ℕ) → (Fin n → Bool) → Jet R n → R
  | 0, _, x => x
  | n+1, select, x =>
      component n (fun i => select i.castSucc)
        (if select (Fin.last n) then TrivSqZeroExt.snd x else TrivSqZeroExt.fst x)

theorem component_empty {R : Type*} (n : ℕ) (x : Jet R n) :
    component n (fun _ => false) x = constantPart n x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [component, constantPart] using ih (TrivSqZeroExt.fst x)


/-- Every element with zero constant term is nilpotent in the iterated jet.
The elementary bound 2^n suffices for finite composition. -/
theorem pow_eq_zero_of_constantPart_zero {R : Type*} [CommRing R]
    (n : ℕ) (x : Jet R n) (h : constantPart n x = 0) :
    x^(2^n : ℕ) = 0 := by
  induction n with
  | zero =>
    change (x : R)^1 = 0
    exact (pow_one (x : R)).trans h
  | succ n ih =>
    let y : TrivSqZeroExt (Jet R n) (Jet R n) := x
    change constantPart n y.fst = 0 at h
    change y^(2^(n+1) : ℕ) = 0
    rw [pow_succ (2 : ℕ), pow_mul, pow_two]
    have hy : (y^(2^n : ℕ)).fst = 0 := by
      rw [TrivSqZeroExt.fst_pow]
      exact ih y.fst h
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_mul, hy]
    · simp [TrivSqZeroExt.snd_mul, hy]

end KAM.I.Coeff
