import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace KAM.I.Coeff

section
variable {ι : Type*} [DecidableEq ι]

/-- Square-free multiplication: the two factors use complementary subsets
of the marked-label set. The coefficients may have repeated frequencies. -/
def squarefreeMul {R : Type*} [Semiring R] (f g : Finset ι → R) (S : Finset ι) : R :=
  ∑ T ∈ S.powerset, f T * g (S \ T)

noncomputable def labelWeight (w : ι → ℝ) (S : Finset ι) : ℝ :=
  ∏ i ∈ S, w i

theorem complementary_weight (w : ι → ℝ) {T S : Finset ι} (h : T ⊆ S) :
    labelWeight w T * labelWeight w (S \ T) = labelWeight w S := by
  unfold labelWeight
  rw [mul_comm]
  exact Finset.prod_sdiff h

/-- Exact support bookkeeping for a product of two coefficient arrays. -/
theorem squarefreeMul_bound (f g : Finset ι → ℝ) (S : Finset ι)
    (w : ι → ℝ) (A B : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ T ⊆ S, |f T| ≤ A * labelWeight w T)
    (hg : ∀ T ⊆ S, |g T| ≤ B * labelWeight w T) :
    |squarefreeMul f g S| ≤ (2 : ℝ)^S.card * A*B*labelWeight w S := by
  unfold squarefreeMul
  calc
    _ ≤ ∑ T ∈ S.powerset, |f T*g (S \ T)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S.powerset, A*B*labelWeight w S := by
      apply Finset.sum_le_sum
      intro T hT
      have hs := Finset.mem_powerset.mp hT
      rw [abs_mul]
      calc
        _ ≤ (A*labelWeight w T)*(B*labelWeight w (S \ T)) := by
          apply mul_le_mul (hf T hs) (hg (S \ T) Finset.sdiff_subset) (abs_nonneg _)
          exact mul_nonneg hA (Finset.prod_nonneg fun i _ => hw i)
        _ = A*B*labelWeight w S := by
          rw [← complementary_weight w hs]
          ring
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow,
        Nat.cast_ofNat]
      ring

/-- One chosen label belongs to exactly one block in every complementary
split. This allows one sharper coefficient estimate, with no extra weight
on the second factor. -/
theorem squarefreeMul_one_refined (f g : Finset ι → ℝ) (S : Finset ι)
    (w : ι → ℝ) (A B δ : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hw : ∀ i, 0 ≤ w i) (j : ι) (hj : j ∈ S)
    (hf : ∀ T ⊆ S, |f T| ≤ A * labelWeight w T)
    (hg : ∀ T ⊆ S, |g T| ≤ B * labelWeight w T)
    (hf' : ∀ T ⊆ S, j ∈ T → |f T| ≤ δ*A*labelWeight w T)
    (hg' : ∀ T ⊆ S, j ∈ T → |g T| ≤ δ*B*labelWeight w T) :
    |squarefreeMul f g S| ≤ (2 : ℝ)^S.card * δ*A*B*labelWeight w S := by
  unfold squarefreeMul
  calc
    _ ≤ ∑ T ∈ S.powerset, |f T*g (S \ T)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S.powerset, δ*A*B*labelWeight w S := by
      apply Finset.sum_le_sum
      intro T hT
      have hs := Finset.mem_powerset.mp hT
      rw [abs_mul, ← complementary_weight w hs]
      by_cases h : j ∈ T
      · have he :=
          mul_le_mul (hf' T hs h) (hg (S \ T) Finset.sdiff_subset) (abs_nonneg _)
            (mul_nonneg (mul_nonneg hδ hA) (Finset.prod_nonneg fun i _ => hw i))
        convert he using 1; ring
      · have hmem : j ∈ S \ T := Finset.mem_sdiff.mpr ⟨hj,h⟩
        have he :=
          mul_le_mul (hf T hs) (hg' (S \ T) Finset.sdiff_subset hmem) (abs_nonneg _)
            (mul_nonneg hA (Finset.prod_nonneg fun i _ => hw i))
        convert he using 1; ring
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow,
        Nat.cast_ofNat]
      ring

/-- Repeated formal products vanish below their order when the constant
term is zero. This justifies truncating the formal reciprocal series. -/
def squarefreePow {R : Type*} [Semiring R] (f : Finset ι → R) : ℕ → Finset ι → R
  | 0, S => if S = ∅ then 1 else 0
  | n+1, S => squarefreeMul f (squarefreePow f n) S

theorem squarefreePow_thin {R : Type*} [Semiring R] (f : Finset ι → R)
    (h0 : f ∅ = 0) (n : ℕ) (S : Finset ι) (h : S.card < n) :
    squarefreePow f n S = 0 := by
  induction n generalizing S with
  | zero => omega
  | succ n ih =>
    unfold squarefreePow squarefreeMul
    apply Finset.sum_eq_zero
    intro T hT
    by_cases ht : T = ∅
    · simp [ht, h0]
    · have hcard : (S \ T).card+T.card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hT)
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
      rw [ih (S \ T) (by omega), mul_zero]

end
end KAM.I.Coeff
