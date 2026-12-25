import KAM.I.CoeffMomentum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open scoped BigOperators

namespace KAM.I.Coeff

/-- The Sobolev exponent allocated to one label at order j. -/
def labelExponent (τ : ℝ) (j : ℕ) : ℝ := 2*τ+(j : ℝ)-1

/-- A derivative on any proper subblock fits the exponent charged on the
parent. The argument applies one label at a time and preserves small labels. -/
theorem unmarked_label_weight (τ x : ℝ) (hx : 1 ≤ x) {i j : ℕ}
    (hij : i < j) (d : ℝ) (hd : d ≤ 1) :
    x^(labelExponent τ i+d) ≤ x^(labelExponent τ j) := by
  apply Real.rpow_le_rpow_of_exponent_le hx
  have h := derivative_exponent_room τ hij
  unfold labelExponent
  linarith

/-- Exact cost of the two marked inversions and the differentiated source. -/
theorem marked_weight_identity (τ γ M : ℝ) (j : ℕ)
    (hj : 0 < j) (hM : 0 < M) :
    M^((j : ℝ)-1) * (((j : ℝ)*M)^τ/γ)^2 =
      ((j : ℝ)^(2*τ)/γ^2) * M^(labelExponent τ j) := by
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hp (x a : ℝ) (hx : 0 < x) : (x^a)^2 = x^(2*a) := by
    rw [sq, ← Real.rpow_add hx]
    congr 1
    ring
  rw [Real.mul_rpow hjR.le hM.le, div_pow, mul_pow, hp _ _ hjR, hp _ _ hM]
  unfold labelExponent
  calc
    _ = ((j : ℝ)^(2*τ)/γ^2) * (M^(2*τ)*M^((j : ℝ)-1)) := by
      ring
    _ = _ := by rw [← Real.rpow_add hM]; congr 2; ring

/-- The order-j weight of the unmarked factors after combining disjoint
subblocks. Each label on the finset is charged by just its own block. -/
theorem unmarked_weights {ι : Type*} (s : Finset ι) (τ : ℝ) (j : ℕ)
    (size d : ι → ℝ) (order : ι → ℕ)
    (hx : ∀ i ∈ s, 1 ≤ size i) (ho : ∀ i ∈ s, order i < j)
    (hd : ∀ i ∈ s, d i ≤ 1) :
    (∏ i ∈ s, (size i)^(labelExponent τ (order i)+d i)) ≤
      ∏ i ∈ s, (size i)^(labelExponent τ j) := by
  apply Finset.prod_le_prod
  · intro i hi
    exact Real.rpow_nonneg (by linarith [hx i hi]) _
  · intro i hi
    exact unmarked_label_weight τ _ (hx i hi) (ho i hi) _ (hd i hi)

/-- A single marked monomial is bounded by the full product weight. The
inputs are the two elementary inverse bounds, a derivative budget j−1
for the marked source, and the individual proper-block assignments. -/
theorem marked_monomial_bound {ι : Type*} (s : Finset ι) (τ γ M : ℝ) (j : ℕ)
    (size d : ι → ℝ) (order : ι → ℕ)
    (hj : 0 < j) (hM : 1 ≤ M) (hγ : 0 < γ)
    (hx : ∀ i ∈ s, 1 ≤ size i) (ho : ∀ i ∈ s, order i < j)
    (hd : ∀ i ∈ s, d i ≤ 1)
    (a b v : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hv : 0 ≤ v)
    (ha' : a ≤ ((j : ℝ)*M)^τ/γ) (hb' : b ≤ ((j : ℝ)*M)^τ/γ)
    (hv' : v ≤ M^((j : ℝ)-1)) :
    a*b*v*(∏ i ∈ s, (size i)^(labelExponent τ (order i)+d i))
      ≤ ((j : ℝ)^(2*τ)/γ^2)*M^(labelExponent τ j)*
        ∏ i ∈ s, (size i)^(labelExponent τ j) := by
  have hw := unmarked_weights s τ j size d order hx ho hd
  have hp : 0 ≤ ∏ i ∈ s, (size i)^(labelExponent τ (order i)+d i) := by
    apply Finset.prod_nonneg
    intro i hi
    exact Real.rpow_nonneg (by linarith [hx i hi]) _
  have hM0 : 0 < M := by linarith
  rw [← marked_weight_identity τ γ M j hj hM0, sq]
  rw [mul_comm (M^((j : ℝ)-1))]
  gcongr

end KAM.I.Coeff
