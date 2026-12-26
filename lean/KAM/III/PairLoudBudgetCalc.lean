import KAM.III.PairLoudIntervalBudget

noncomputable section
namespace KAM.III.History.Loud
open Finset

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem IteratedBudget.add {n : ℕ} {B C : ℝ} {f g : E → F}
    (hf : IteratedBudget n B f) (hg : IteratedBudget n C g) : IteratedBudget n (B+C) (f+g) := by
  refine ⟨hf.1.add hg.1,fun j hj x => ?_⟩
  rw [iteratedFDeriv_add (hf.1.of_le (by exact_mod_cast hj)) (hg.1.of_le (by exact_mod_cast hj))]
  exact (norm_add_le ..).trans (add_le_add (hf.2 j hj x) (hg.2 j hj x))

theorem IteratedBudget.sub {n : ℕ} {B C : ℝ} {f g : E → F}
    (hf : IteratedBudget n B f) (hg : IteratedBudget n C g) : IteratedBudget n (B+C) (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem IteratedBudget.linear {n : ℕ} {B : ℝ} {f : E → F} (L : F →L[ℝ] G)
    (hf : IteratedBudget n B f) : IteratedBudget n (‖L‖*B) (L ∘ f) := by
  refine ⟨L.contDiff.comp hf.1,fun j hj x => ?_⟩
  rw [L.iteratedFDeriv_comp_left hf.1.contDiffAt (by exact_mod_cast hj)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hf.2 j hj x) (norm_nonneg _))

theorem IteratedBudget.translate {n : ℕ} {B : ℝ} {f : E → F}
    (hf : IteratedBudget n B f) (v : E) :
    IteratedBudget n B (fun x => f (x+v)) := by
  refine ⟨hf.1.comp (contDiff_id.add contDiff_const),fun j hj x => ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  exact hf.2 j hj (x+v)

theorem IteratedBudget.const_smul {n : ℕ} {B : ℝ} {f : E → F} (hf : IteratedBudget n B f)
    (t : ℝ) : IteratedBudget n (|t| * B) (fun x => t • f x) := by
  let L : F →L[ℝ] F := t • ContinuousLinearMap.id ℝ F
  have hL : ‖L‖ ≤ |t| := by
    dsimp [L]
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  exact (hf.linear L).mono (mul_le_mul_of_nonneg_right hL hf.nonneg)

theorem IteratedBudget.clm_apply {n : ℕ} {B C : ℝ} {f : E → F →L[ℝ] G} {g : E → F}
    (hf : IteratedBudget n B f) (hg : IteratedBudget n C g) :
    IteratedBudget n (binomBudget n*B*C) (fun x => f x (g x)) := by
  refine ⟨hf.1.clm_apply hg.1,fun j hj x => ?_⟩
  have H := norm_iteratedFDeriv_clm_apply hf.1 hg.1 x (by exact_mod_cast hj)
  refine H.trans ?_
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i:ℝ)*B*C := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hf.2 i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj) x) (by positivity))
        (hg.2 (j-i) ((Nat.sub_le _ _).trans hj) x) (norm_nonneg _) (by positivity [hf.nonneg])
    _ = (∑ i ∈ range (j+1), (j.choose i:ℝ))*B*C := by rw [sum_mul,sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (single_le_sum (f:=fun j => ∑ i ∈ range (j+1), (j.choose i:ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))) hf.nonneg) hg.nonneg

theorem IteratedBudget.add_id_deriv {n : ℕ} {B : ℝ} {f : E → E}
    (hf : IteratedBudget n B f) :
    ∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (id+f) x‖ ≤ 1+B := by
  intro j h₁ h₂ x
  rw [iteratedFDeriv_add contDiff_id (hf.1.of_le (by exact_mod_cast h₂))]
  exact (norm_add_le ..).trans (add_le_add (iterated_id_bound h₁ x) (hf.2 j h₂ x))

end
end KAM.III.History.Loud
