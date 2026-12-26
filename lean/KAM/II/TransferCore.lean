import KAM.II.TransferCross
import KAM.II.TransferSource

/-! Two versions of the central estimate, with a common proof of the
shifted-product bound. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip
variable {ω M C : ℝ} {P Q L : ℕ} {F : Strip.Seq} {d : ℤ → ℝ}


abbrev selected (P L : ℕ) (i : ℤ) : Prop :=
  |(i:ℝ)-L| ≤ (L:ℝ)/10 ∧ (P:ℤ) ∣ i



def pick (P L : ℕ) (F : Strip.Seq) (i : ℤ) :=
  if selected P L i then ‖F i‖ else 0

theorem pick_le (P L : ℕ) (F : Strip.Seq) (i : ℤ) : pick P L F i ≤ ‖F i‖ := by
  unfold pick; split <;> simp

theorem pick_nn (P L : ℕ) (F : Strip.Seq) (i : ℤ) : 0 ≤ pick P L F i := by
  unfold pick; split <;> positivity

theorem pick_mem (P L : ℕ) (hf : Mem 0 F) : Summable (pick P L F) :=
  Summable.of_nonneg_of_le (pick_nn _ _ _) (pick_le _ _ _) (hf.abs_summable le_rfl)

theorem proj_nn (P L : ℕ) (F : Strip.Seq) : 0 ≤ projectedMass P L F :=
  tsum_nonneg (pick_nn P L F)

def allowance (fine : Bool) (P Q L : ℕ) (F : Strip.Seq) (M : ℝ) :=
  if fine then projectedMass P L F + ((L:ℝ)/Q)*M else M
theorem allowance_nn (fine : Bool) (P Q L : ℕ) (F : Strip.Seq) (h : 0 ≤ M) :
    0 ≤ allowance fine P Q L F M := by
  unfold allowance
  have h₀ := proj_nn P L F
  split <;> positivity

theorem protected_product (hp : 0 < P) (hq : 0 < Q) (hl : 0 < L)
    (hc : 0 < C) (h : ResidueCost ω P Q L C d)
    (hf : Mem 0 F) (hm : ResidueBound P F M) (s : Finset ℤ) (j : ℤ)
    (hs : ∀ i ∈ s, |(i:ℝ)-L| ≤ (L:ℝ)/10) (fine : Bool) :
    ∑ i ∈ s, d i*d (i+j)*‖F i‖ ≤
      C * (centralScale P Q L)^2 * allowance fine P Q L F M := by
  cases fine
  · exact (pair_cost hp hq hl h hf hm s j).trans_eq (by simp [allowance]; ring)
  have hb (i : ℤ) (hi : i ∈ s) : d i*d (i+j)*‖F i‖ ≤
      C * (centralScale P Q L)^2 * pick P L F i + otherResidue P d i*d (i+j)*‖F i‖ := by
    unfold pick selected otherResidue
    by_cases h₀ : (P:ℤ) ∣ i
    · rw [if_pos (And.intro (hs i hi) h₀),if_pos h₀,zero_mul,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_right (row_product hp h i (i+j)) (norm_nonneg _)
    simp [h₀]
  have ht := (pick_mem P L hf).sum_le_tsum s (fun i _ => pick_nn _ _ _ i)
  change _ ≤ projectedMass P L F at ht
  apply (Finset.sum_le_sum hb).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
    (nonzero_cost hp hq hl h hf hm s j)).trans_eq ?_
  simp only [allowance,if_true,centralScale]
  field_simp

end KAM.II.Transfer
