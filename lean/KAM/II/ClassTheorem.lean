import KAM.II.ClassConclusion
import KAM.II.ArithmeticFixed

namespace KAM.II

theorem th_class {τ r s : ℝ} (ht : 1 ≤ τ) (hr : 2*τ+1 ≤ r)
    (hs : 0 ≤ s) (ha : 2*τ ≤ r-s) :
    (ClassTest.criterion τ r s ↔
      ∀ {ω γ : ℝ}, Assumptions ω τ γ r s →
        LinearLaw ω (r-s) (fun N t => actualJ ω r s N (fun _ => True) t)) ∧
    (ClassTest.criterion τ r s → ∀ γ : ℝ, 0 < γ → UniformLinear τ γ r s) ∧
    (¬ClassTest.criterion τ r s → ∃ ω : ℝ, ∃ _a : Assumptions ω τ 1 r s,
      ¬ LinearLaw ω (r-s) (fun N t => actualJ ω r s N (fun _ => True) t) ∧
        ClassDiverges ω r s) :=
  th_class_of_estimates ht hr hs ha (fun _ hγ => uniform_estimate ht hγ hr hs)

end KAM.II
