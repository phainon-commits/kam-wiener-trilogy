import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Discrete summation by parts with a pointwise phase defect. Its
contribution is weighted by the actual reciprocal on each site. -/
noncomputable section
namespace KAM.III
open Finset

theorem signed_abel_identity (b z : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (n+1), b i*(z i-z (i+1))) =
      b 0*z 0-b n*z (n+1) + ∑ i ∈ range n, (b (i+1)-b i)*z (i+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ (n := n+1),ih,sum_range_succ (n := n)]
    ring

def phaseDefect (z q : ℕ → ℂ) (i : ℕ) : ℂ := z (i+1)-q i*z i

def reciprocalPhase (q : ℕ → ℂ) (i : ℕ) : ℂ := (1-q i)⁻¹

def signedQuotient (a q : ℕ → ℂ) (i : ℕ) : ℂ := a i*reciprocalPhase q i

theorem signed_phase_identity (a q z : ℕ → ℂ) (n : ℕ)
    (hq : ∀ i ≤ n, q i ≠ 1) :
    (∑ i ∈ range (n+1), a i*z i) =
      signedQuotient a q 0*z 0-signedQuotient a q n*z (n+1) +
      (∑ i ∈ range n, (signedQuotient a q (i+1)-signedQuotient a q i)*z (i+1)) +
      ∑ i ∈ range (n+1), signedQuotient a q i*phaseDefect z q i := by
  rw [← signed_abel_identity,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : signedQuotient a q i*(1-q i) = a i := by
    unfold signedQuotient reciprocalPhase
    rw [mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr (hq i hi').symm),mul_one]
  unfold phaseDefect
  rw [← mul_add,sub_add_sub_cancel]
  calc
    _ = (signedQuotient a q i*(1-q i))*z i := by rw [he]
    _ = _ := by ring

theorem signed_quotient_variation (a q : ℕ → ℂ) (n : ℕ) {B : ℝ}
    (ha : ∀ i ≤ n, ‖a i‖ ≤ 1)
    (hq : ∀ i ≤ n, ‖reciprocalPhase q i‖ ≤ B) :
    (∑ i ∈ range n, ‖signedQuotient a q (i+1)-signedQuotient a q i‖) ≤
      B*(∑ i ∈ range n, ‖a (i+1)-a i‖) +
      ∑ i ∈ range n, ‖reciprocalPhase q (i+1)-reciprocalPhase q i‖ := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  unfold signedQuotient
  rw [show a (i+1)*reciprocalPhase q (i+1)-a i*reciprocalPhase q i =
    (a (i+1)-a i)*reciprocalPhase q (i+1) +
      a i*(reciprocalPhase q (i+1)-reciprocalPhase q i) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine add_le_add ?_ (mul_le_of_le_one_left (norm_nonneg _) (ha _ hi'.le))
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hq _ hi') (norm_nonneg _)

theorem signed_abel_with_defect (a q z : ℕ → ℂ) (n : ℕ) {B : ℝ}
    (ha : ∀ i ≤ n, ‖a i‖ ≤ 1) (hz : ∀ i ≤ n+1, ‖z i‖ ≤ 1)
    (hq₀ : ∀ i ≤ n, q i ≠ 1) (hq : ∀ i ≤ n, ‖reciprocalPhase q i‖ ≤ B) :
    ‖∑ i ∈ range (n+1), a i*z i‖ ≤
      2*B+B*(∑ i ∈ range n, ‖a (i+1)-a i‖) +
      (∑ i ∈ range n, ‖reciprocalPhase q (i+1)-reciprocalPhase q i‖) +
      ∑ i ∈ range (n+1), ‖phaseDefect z q i‖ * ‖reciprocalPhase q i‖ := by
  have hb (i : ℕ) (hi : i ≤ n) : ‖signedQuotient a q i‖ ≤ B := by
    rw [signedQuotient,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i hi)).trans (hq i hi)
  have hEnd : ‖signedQuotient a q 0*z 0-signedQuotient a q n*z (n+1)‖ ≤ 2*B := by
    have hprod (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n+1) :
        ‖signedQuotient a q i*z j‖ ≤ B := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hz j hj)).trans (hb i hi)
    exact (norm_sub_le _ _).trans ((add_le_add (hprod 0 0 (Nat.zero_le _) (Nat.zero_le _))
      (hprod n (n+1) le_rfl le_rfl)).trans_eq (by ring))
  have hVar : ‖∑ i ∈ range n, (signedQuotient a q (i+1)-signedQuotient a q i)*z (i+1)‖ ≤
      B*(∑ i ∈ range n, ‖a (i+1)-a i‖) +
        ∑ i ∈ range n, ‖reciprocalPhase q (i+1)-reciprocalPhase q i‖ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun i hi => ?_)).trans
      (signed_quotient_variation a q n ha hq))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hz (i+1) (by have := mem_range.mp hi; omega))
  have hErr : ‖∑ i ∈ range (n+1), signedQuotient a q i*phaseDefect z q i‖ ≤
      ∑ i ∈ range (n+1), ‖phaseDefect z q i‖*‖reciprocalPhase q i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum (fun i hi => ?_))
    rw [signedQuotient,norm_mul,norm_mul,mul_assoc,mul_comm ‖phaseDefect z q i‖]
    exact mul_le_of_le_one_left (by positivity) (ha i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [signed_phase_identity a q z n hq₀]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hEnd hVar))
    hErr).trans_eq (by ring))

end KAM.III

