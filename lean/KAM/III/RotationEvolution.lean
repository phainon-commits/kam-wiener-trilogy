import KAM.III.RotationTransport
import KAM.III.Params
import Mathlib.Tactic.IntervalCases

/-! Bounds for the differentiated transport identity. All jets are
normalised by powers of the current physical Fourier cutoff S. The
logarithmic-curvature coefficients carry an additional factor S. -/
noncomputable section
namespace KAM.III
open Finset

def scaledRotationSource (b e : ℕ → ℝ) (j : ℕ) : ℝ :=
  e (j+2) + ∑ k ∈ range (j+2), ((j+1).choose k:ℝ)*b k*e (j+1-k)

def scaledRotationCoupling (w z : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range (j+1), ((j+1).choose (k+1):ℝ)*w (k+1)*z (j-k)

theorem scaledRotationSource_bound {b e : ℕ → ℝ} {B E : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hb : ∀ j ≤ 3, |b j| ≤ B) (he : ∀ j ≤ 4, |e j| ≤ E)
    {j : ℕ} (hj : j ≤ 2) :
    |scaledRotationSource b e j| ≤ (1+8*B)*E := by
  have hcoeff : (∑ k ∈ range (j+2), ((j+1).choose k:ℝ)) ≤ 8 := by
    interval_cases j <;> norm_num [Finset.sum_range_succ,Nat.choose]
  have hbound (k : ℕ) (hk : k ∈ range (j+2)) :
      |((j+1).choose k:ℝ)*b k*e (j+1-k)| ≤ ((j+1).choose k:ℝ)*(B*E) := by
    have hk' : k ≤ 3 := by have := mem_range.mp hk; omega
    have hk'' : j+1-k ≤ 4 := by omega
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hb k hk') (he _ hk'') (abs_nonneg _) hB)
      (Nat.cast_nonneg _)).trans_eq' (by ring)
  have hsum : |∑ k ∈ range (j+2), ((j+1).choose k:ℝ)*b k*e (j+1-k)| ≤ 8*(B*E) := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans (by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hB hE)))
  unfold scaledRotationSource
  exact ((abs_add_le _ _).trans (add_le_add (he _ (by omega)) hsum)).trans_eq (by ring)

theorem scaledRotationCoupling_bound {w z : ℕ → ℝ} {W Z : ℝ}
    (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hw : ∀ j ≤ 3, |w j| ≤ W) (hz : ∀ j ≤ 2, |z j| ≤ Z)
    {j : ℕ} (hj : j ≤ 2) :
    |scaledRotationCoupling w z j| ≤ 7*W*Z := by
  have hcoeff : (∑ k ∈ range (j+1), ((j+1).choose (k+1):ℝ)) ≤ 7 := by
    interval_cases j <;> norm_num [Finset.sum_range_succ,Nat.choose]
  have hbound (k : ℕ) (hk : k ∈ range (j+1)) :
      |((j+1).choose (k+1):ℝ)*w (k+1)*z (j-k)| ≤ ((j+1).choose (k+1):ℝ)*(W*Z) := by
    have hk' : k+1 ≤ 3 := by have := mem_range.mp hk; omega
    have hk'' : j-k ≤ 2 := by omega
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ = ((j+1).choose (k+1):ℝ)*(|w (k+1)| *|z (j-k)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (hw _ hk') (hz _ hk'') (abs_nonneg _) hW) (Nat.cast_nonneg _)
  unfold scaledRotationCoupling
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans ?_)
  rw [← sum_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hW hZ)

theorem scaledRotation_transport_bnd {S B E W Z : ℝ} {b e w z : ℕ → ℝ}
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hE : 0 ≤ E) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (hb : ∀ j ≤ 3, |b j| ≤ B) (he : ∀ j ≤ 4, |e j| ≤ E)
    (hw : ∀ j ≤ 3, |w j| ≤ W) (hz : ∀ j ≤ 2, |z j| ≤ Z)
    {j : ℕ} (hj : j ≤ 2) :
    |S^2*scaledRotationSource b e j+S*scaledRotationCoupling w z j| ≤
      S^2*((1+8*B)*E)+(7*S*W)*Z := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg S),abs_of_nonneg hS]
  refine (add_le_add (mul_le_mul_of_nonneg_left (scaledRotationSource_bound hB hE hb he hj)
    (sq_nonneg S)) (mul_le_mul_of_nonneg_left (scaledRotationCoupling_bound hW hZ hw hz hj) hS)) |>.trans_eq ?_
  ring

end KAM.III

