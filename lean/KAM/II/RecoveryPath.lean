import KAM.II.Recovery
import Mathlib.Analysis.Calculus.MeanValue

/-! Controlling any number of hidden pairs by estimates on single real segments. -/
namespace KAM.II.Recovery
open Filter
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Zero-length segments are allowed. The initial observation stays fixed in
the right side of the derivative bound for all segments. -/
structure TailPath (u : X → Y) (H : I → X) (v : X → I → Y) (g f : X) (t ρ E : ℝ) where
  x : ℕ → X
  i : ℕ → I
  a : ℕ → ℝ
  start : x 0 = g
  step : ∀ n, x (n+1) = x n + a n • H (i n)
  nonneg : ∀ n, 0 ≤ a n
  budget : ∀ n, ∑ j ∈ Finset.range n, a j ≤ t-‖g‖
  limit : Tendsto (fun n => u (x n)) atTop (nhds (u f))
  deriv : ∀ n z, z ∈ Set.Icc (0:ℝ) (a n) →
    HasDerivWithinAt (fun y : ℝ => u (x n + y • H (i n)))
      (v (x n + z • H (i n)) (i n)) (Set.Icc (0:ℝ) (a n)) z
  compare : ∀ n z, z ∈ Set.Icc (0:ℝ) (a n) →
    ‖v (x n + z • H (i n)) (i n)‖ ≤ max ρ ‖v g (i n)‖ + E

variable {u : X → Y} {H : I → X} {v : X → I → Y} {g f : X} {t ρ E : ℝ}

theorem TailPath.segment (s : TailPath u H v g f t ρ E) (n : ℕ) :
    ‖u (s.x (n+1)) - u (s.x n)‖ ≤ (max ρ ‖v g (s.i n)‖ + E)*s.a n := by
  have h := (convex_Icc 0 (s.a n)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (s.deriv n) (s.compare n) (Set.left_mem_Icc.mpr (s.nonneg n))
    (Set.right_mem_Icc.mpr (s.nonneg n))
  rw [s.step]
  simpa only [zero_smul,add_zero,sub_zero,Real.norm_of_nonneg (s.nonneg n)] using h

theorem TailPath.bound (s : TailPath u H v g f t ρ E) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i, (t-‖g‖)*(max ρ ‖v g i‖+E) ≤ B) :
    ‖u f - u g‖ ≤ B := by
  have hfin : ∀ n, (t-‖g‖)*‖u (s.x n)-u g‖ ≤ B*∑ j ∈ Finset.range n, s.a j := by
    intro n
    induction n with
    | zero => simp [s.start]
    | succ n ih =>
      have h0 : 0 ≤ t-‖g‖ := by simpa using s.budget 0
      rw [Finset.sum_range_succ, mul_add, add_comm (B*_)]
      apply (mul_le_mul_of_nonneg_left
        (norm_sub_le_norm_sub_add_norm_sub _ (u (s.x n)) _) h0).trans
      rw [mul_add]
      apply add_le_add _ ih
      apply (mul_le_mul_of_nonneg_left (s.segment n) h0).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h _) (s.nonneg n)
  apply le_of_tendsto (s.limit.sub_const (u g)).norm
  apply Eventually.of_forall
  intro n
  rcases lt_or_ge ‖g‖ t with hg|hg
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hg)
    rw [mul_comm _ B]
    exact (hfin n).trans (mul_le_mul_of_nonneg_left (s.budget n) hB)
  · have hz : ∀ j, s.a j = 0 := by
      intro j
      have hb := s.budget (j+1)
      rw [Finset.sum_range_succ] at hb
      have hs : 0 ≤ ∑ k ∈ Finset.range j, s.a k := Finset.sum_nonneg (fun k _ => s.nonneg k)
      linarith [s.nonneg j]
    have he : s.x n = g := by
      induction n with
      | zero => exact s.start
      | succ n ih => rw [s.step, hz, zero_smul,add_zero,ih]
    simpa only [he,sub_self,norm_zero] using hB

end KAM.II.Recovery
