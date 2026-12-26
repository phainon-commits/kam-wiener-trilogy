import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace KAM.II.Packet

noncomputable def weight (a : ℝ) (n : ℤ) : ℝ := 1 / (1 + a * |(n : ℝ)|)^2

theorem weight_nonneg (a : ℝ) (n : ℤ) : 0 ≤ weight a n := by
  unfold weight
  positivity

theorem weight_summable (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    Summable (weight a) ∧ (∑' n, weight a n) ≤ 3 / a := by
  let u : ℕ → ℝ := fun n => 1 / (1 + a * (n : ℝ))
  let v : ℕ → ℝ := fun n => 1 / (1 + a * (↑n + 1))^2
  have hu (n : ℕ) : 0 < 1 + a * (n : ℝ) := by positivity
  have hv (n : ℕ) : 0 < 1 + a * ((n : ℝ) + 1) := by positivity
  have hs (n : ℕ) : v n ≤ (u n - u (n+1)) / a := by
    change _ ≤ (1 / (1 + a * (n : ℝ)) - 1 / (1 + a * ((n+1 : ℕ) : ℝ))) / a
    push_cast
    have hstep : 1 + a * (n : ℝ) ≤ 1 + a * ((n : ℝ) + 1) := by linarith
    have hdiv := one_div_le_one_div_of_le (hu n) hstep
    unfold v
    rw [pow_two, ← div_div]
    refine (div_le_div_of_nonneg_right hdiv (hv n).le).trans_eq ?_
    field_simp [ha.ne', (hu n).ne', (hv n).ne']
    ring
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, v n ≤ 1 / a := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, (u n - u (n+1)) / a :=
        Finset.sum_le_sum fun n _ => hs n
      _ = (u 0 - u N) / a := by
        rw [← Finset.sum_div]
        congr 1
        induction N with
        | zero => simp
        | succ N h => rw [Finset.sum_range_succ, h]; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ ha.le
        have : 0 ≤ u N := by unfold u; positivity
        simpa [u] using sub_le_self (u 0) this
  have hvnon (n : ℕ) : 0 ≤ v n := by unfold v; positivity
  have hvs : Summable v := summable_of_sum_range_le hvnon hsum
  have hvt : ∑' n, v n ≤ 1 / a := Real.tsum_le_of_sum_range_le hvnon hsum
  have he : Function.Even (weight a) := fun n => by simp [weight]
  have hshift : (fun n : ℕ => weight a ((n : ℤ)+1)) = v := by
    funext n
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    simp [weight, v, abs_of_nonneg hn]
  have hnat : Summable (fun n : ℕ => weight a n) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.cast_add, Nat.cast_one, hshift] using hvs
  have hi : Summable (weight a) := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hnat, by
      have hn : (fun n : ℕ => weight a (- (n : ℤ))) = fun n : ℕ => weight a n :=
        funext fun n => he (n : ℤ)
      rw [hn]
      exact hnat⟩
  refine ⟨hi, ?_⟩
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he hi]
  have hp : (∑' n : ℕ+, weight a (n : ℕ)) = ∑' n : ℕ, v n := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => weight a n), ← hshift]
    simp only [Int.natCast_succ]
  rw [two_nsmul]
  change weight a 0 + ((∑' n : ℕ+, weight a (n : ℕ)) + ∑' n : ℕ+, weight a (n : ℕ)) ≤ _
  rw [hp]
  simp only [weight, Int.cast_zero, abs_zero, mul_zero, add_zero, one_pow, div_one]
  calc
    _ ≤ 1 + 2 * (1 / a) := by linarith
    _ ≤ _ := by
      have := (le_div_iff₀ ha).2 (by simpa using ha₁ : 1 * a ≤ 1)
      rw [show 3 / a = 3 * (1/a) by ring]; linarith

end KAM.II.Packet




