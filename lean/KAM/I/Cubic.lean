import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Field.Basic

/-! Exact third-order mixed coefficient and cancellation of the repeated
divisor in Paper I, §2. The normalization removes the common (2πi) factors.
The symbols A_k stand for the positive inverse-square divisors. -/

namespace KAM.I.Cubic

section Ring
variable {R : Type*} [CommRing R]

/-- The signed second-order term after dividing out 2πi. Resonant zero
momentum is projected out by setting the corresponding coefficient to zero. -/
def second (A : ℤ → R) (k l : ℤ) : R :=
  if k+l = 0 then 0 else A (k+l) * ((k : R)*A l + (l : R)*A k)

/-- Direct order-three expansion. There are three choices of root for each
of the quadratic term and the first-derivative-with-second-order term. -/
def third (A : ℤ → R) (k l m : ℤ) : R :=
  A (k+l+m) *
    ((k : R)^2 * A l * A m + (l : R)^2 * A k * A m + (m : R)^2 * A k * A l +
     (k : R)*second A l m + (l : R)*second A k m + (m : R)*second A k l)

theorem repeated_divisor (A : ℤ → R) (q : ℤ) (hq : 1 < q)
    (hs : A (-1) = A 1) :
    third A q 1 (-1) =
      A q^2 * (2*A 1 - A (q+1) - A (q-1)) +
      (q : R)*A q*A 1*(A (q-1) - A (q+1)) +
      (q : R)^2*A q*A 1^2 := by
  have hminus : q + -1 ≠ 0 := by omega
  have hplus : q + 1 ≠ 0 := by omega
  have hsum : q + 1 + -1 = q := by omega
  have hsub : q + -1 = q - 1 := by omega
  simp [third, second, hsum, hminus, hplus, hs]
  rw [hsub]
  ring

end Ring

section Field
variable {R : Type*} [Field R]

/-- As a rational function of a Fourier phase, the inverse squared divisor
is the reciprocal of 2 - x - x⁻¹. -/
def phaseWeight (x : R) : R := -x / (x-1)^2

theorem phaseWeight_inverse (x : R) (hx : x ≠ 0) (h1 : x ≠ 1) :
    phaseWeight x = (2 - x - x⁻¹)⁻¹ := by
  have e : 2 - x - x⁻¹ = -(x-1)^2/x := by
    field_simp
    ring
  rw [e]
  unfold phaseWeight
  have hn : x-1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp

theorem phaseWeight_sub (x y : R) (hx : x ≠ 1) (hy : y ≠ 1) :
    phaseWeight x - phaseWeight y =
      (x-y)*(x*y-1) / ((x-1)^2*(y-1)^2) := by
  have hx' : x-1 ≠ 0 := sub_ne_zero.mpr hx
  have hy' : y-1 ≠ 0 := sub_ne_zero.mpr hy
  unfold phaseWeight
  field_simp
  ring


theorem phaseWeight_div (x y : R) (hx : x ≠ 0) (hyx : y-x ≠ 0) :
    phaseWeight (y/x) = -x*y/(y-x)^2 := by
  have h : y/x - 1 = (y-x)/x := by field_simp
  unfold phaseWeight
  rw [h]
  field_simp

/-- The order-two centered difference has an exact square factor. -/
theorem centered_factor (x y : R) (hx : x ≠ 0)
    (hy : y-1 ≠ 0) (hp : x*y-1 ≠ 0) (hm : y-x ≠ 0) :
    2*phaseWeight y - phaseWeight (x*y) - phaseWeight (y/x) =
      (x-1)^2 *
        (y*(x*(y-1)^2*(y^2+4*y+1)-2*(x-1)^2*y^2)) /
        ((y-1)^2*(x*y-1)^2*(y-x)^2) := by
  rw [phaseWeight_div x y hx hm]
  unfold phaseWeight
  generalize ha : y-1 = a at *
  generalize hb : x*y-1 = b at *
  generalize hc : y-x = c at *
  field_simp
  rw [← ha, ← hb, ← hc]
  ring

/-- The antisymmetric difference has one exact factor of the small phase. -/
theorem odd_factor (x y : R) (hx : x ≠ 0)
    (hp : x*y-1 ≠ 0) (hm : y-x ≠ 0) :
    phaseWeight (y/x) - phaseWeight (x*y) =
      -(x-1)*x*(x+1)*y*(y^2-1) / ((x*y-1)^2*(y-x)^2) := by
  rw [phaseWeight_div x y hx hm]
  unfold phaseWeight
  field_simp
  ring

/-- Multiplying the centered difference by one inverse divisor cancels the
entire singular factor at x=1. The remaining denominators are shifted. -/
theorem cancel_one_repeated_factor (x y : R) (hx : x ≠ 0) (h1 : x-1 ≠ 0)
    (hy : y-1 ≠ 0) (hp : x*y-1 ≠ 0) (hm : y-x ≠ 0) :
    phaseWeight x *
      (2*phaseWeight y - phaseWeight (x*y) - phaseWeight (y/x)) =
      -x * (y*(x*(y-1)^2*(y^2+4*y+1)-2*(x-1)^2*y^2)) /
        ((y-1)^2*(x*y-1)^2*(y-x)^2) := by
  rw [centered_factor x y hx hy hp hm]
  unfold phaseWeight
  field_simp

end Field
end KAM.I.Cubic
