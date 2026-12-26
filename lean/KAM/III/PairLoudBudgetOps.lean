import KAM.III.PairLoudRecip

noncomputable section
namespace KAM.III.History.Loud
open Finset

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def binomBudget (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), ∑ i ∈ range (j+1), (j.choose i:ℝ)

theorem binomBudget_nonneg (n : ℕ) : 0 ≤ binomBudget n := by
  unfold binomBudget
  positivity

theorem IteratedBudget.smul {n : ℕ} {B C : ℝ} {f : E → ℝ} {g : E → F}
    (hf : IteratedBudget n B f) (hg : IteratedBudget n C g) :
    IteratedBudget n (binomBudget n*B*C) (fun x => f x • g x) := by
  refine ⟨hf.1.smul hg.1,fun j hj x => ?_⟩
  have H := norm_iteratedFDeriv_smul_le hf.1 hg.1 x (by exact_mod_cast hj)
  refine H.trans ?_
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i:ℝ)*B*C := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hf.2 i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj) x) (by positivity))
        (hg.2 (j-i) ((Nat.sub_le _ _).trans hj) x) (norm_nonneg _) (by positivity [hf.nonneg])
    _ = (∑ i ∈ range (j+1), (j.choose i:ℝ))*B*C := by
      rw [sum_mul,sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (single_le_sum (f:=fun j => ∑ i ∈ range (j+1), (j.choose i:ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))) hf.nonneg) hg.nonneg

theorem IteratedBudget.neg {n : ℕ} {B : ℝ} {f : E → F} (hf : IteratedBudget n B f) :
    IteratedBudget n B (fun x => -f x) := by
  refine ⟨hf.1.neg,fun j hj x => ?_⟩
  change ‖iteratedFDeriv ℝ j (-f) x‖ ≤ _
  rw [iteratedFDeriv_neg_apply,norm_neg]
  exact hf.2 j hj x

theorem iterated_id_bound {n : ℕ} (hn : 1 ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ n (id : E → E) x‖ ≤ 1 := by
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_one, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  · rw [← norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ (id : E → E)=fun _ => ContinuousLinearMap.id ℝ E :=
      funext (fun _ => fderiv_id)
    rw [he,iteratedFDeriv_succ_const]
    simp

theorem IteratedBudget.shift_positive {n : ℕ} {B : ℝ} {s : E → ℝ}
    (hs : IteratedBudget n B s) (ν : E) :
    ∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j (inverseShift ν s) x‖ ≤ 1+B*‖ν‖ := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight ν
  have hL : ‖L‖ ≤ ‖ν‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun t => by
    dsimp [L]
    rw [norm_smul,Real.norm_eq_abs,mul_comm])
  intro j hj hj' x
  have hsc : ContDiff ℝ j s := hs.1.of_le (by exact_mod_cast hj')
  change ‖iteratedFDeriv ℝ j ((id : E → E)+(L ∘ s)) x‖ ≤ _
  rw [iteratedFDeriv_add contDiff_id (L.contDiff.comp hsc)]
  refine (norm_add_le _ _).trans (add_le_add (iterated_id_bound hj x) ?_)
  rw [L.iteratedFDeriv_comp_left hsc.contDiffAt le_rfl]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul hL (hs.2 j hj' x) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))

end
end KAM.III.History.Loud
