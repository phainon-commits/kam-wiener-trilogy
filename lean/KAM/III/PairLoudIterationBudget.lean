import KAM.III.PairLoudJetProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
namespace KAM.III.History.Loud

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Bounds for all iterated derivatives, using the joint multilinear operator norm. -/
def IteratedBudget {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (B : ℝ) (f : E → F) : Prop :=
  ContDiff ℝ n f ∧ ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B

theorem IteratedBudget.toJets {n : ℕ} {B : ℝ} {f : E → F}
    (h : IteratedBudget n B f) : BoundedJets n B f :=
  BoundedJets.of_iterated h.1 h.2

theorem IteratedBudget.mono {n : ℕ} {A B : ℝ} {f : E → F}
    (h : IteratedBudget n A f) (hAB : A ≤ B) : IteratedBudget n B f :=
  ⟨h.1,fun j hj x => (h.2 j hj x).trans hAB⟩

theorem IteratedBudget.nonneg {n : ℕ} {A : ℝ} {f : E → F}
    (h : IteratedBudget n A f) : 0 ≤ A :=
  (norm_nonneg _).trans (h.2 0 (Nat.zero_le _) 0)

/-- The map into a profile need only have bounded derivatives of positive order. -/
theorem IteratedBudget.comp {n : ℕ} {B D : ℝ} {f : E → F} {g : F → G}
    (hg : IteratedBudget n B g) (hf : ContDiff ℝ n f) (hD : 1 ≤ D)
    (h : ∀ j, 1 ≤ j → j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ D) :
    IteratedBudget n (n.factorial*D^n*B) (g ∘ f) := by
  refine ⟨hg.1.comp hf,fun j hj x => ?_⟩
  have hb := hg.nonneg
  have hDj : ∀ i : ℕ, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i := by
    intro i hi hij
    exact (h i hi (hij.trans hj) x).trans (by simpa using pow_le_pow_right₀ hD hi)
  have H := norm_iteratedFDeriv_comp_le hg.1 hf (by exact_mod_cast hj) x
    (fun i hi => hg.2 i (hi.trans hj) (f x)) hDj
  refine H.trans ?_
  have hfact : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  calc
    _ = j.factorial*D^j*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hfact (pow_le_pow_right₀ hD hj) (pow_nonneg (zero_le_one.trans hD) _) (by positivity)) hb

theorem IteratedBudget.direction {n : ℕ} {B : ℝ} {f : E → F}
    (hf : IteratedBudget (n+1) B f) (v : E) :
    IteratedBudget n (B*‖v‖) (fun x => fderiv ℝ f x v) := by
  let L := ContinuousLinearMap.apply ℝ F v
  have hL : ‖L‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun H => by
    rw [ContinuousLinearMap.apply_apply,mul_comm]
    exact H.le_opNorm _)
  have hdiff : ContDiff ℝ n (fderiv ℝ f) := hf.1.fderiv_right (by rw [Nat.cast_succ])
  refine ⟨L.contDiff.comp hdiff,fun j hj x => ?_⟩
  change ‖iteratedFDeriv ℝ j (L ∘ fderiv ℝ f) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hdiff.contDiffAt (by exact_mod_cast hj)]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  have hB : ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ ≤ B := by
    rw [norm_iteratedFDeriv_fderiv]
    exact hf.2 (j+1) (Nat.succ_le_succ hj) x
  exact (mul_le_mul hL hB (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

end
end KAM.III.History.Loud
