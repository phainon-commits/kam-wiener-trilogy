import KAM.II.ClassDivergence

noncomputable section
namespace KAM.II

/-- Class-wide linear recovery, including its common constants at each fixed
Diophantine constant, and the single-rotation sequential counterexample. -/
theorem th_class_of_estimates {τ r s : ℝ} (ht : 1 ≤ τ) (hr : 2*τ+1 ≤ r)
    (hs : 0 ≤ s) (ha : 2*τ ≤ r-s)
    (he : ∀ γ : ℝ, 0 < γ → UniformEstimate τ γ r s) :
    (ClassTest.criterion τ r s ↔
      ∀ {ω γ : ℝ}, Assumptions ω τ γ r s →
        LinearLaw ω (r-s) (fun N t => actualJ ω r s N (fun _ => True) t)) ∧
    (ClassTest.criterion τ r s → ∀ γ : ℝ, 0 < γ → UniformLinear τ γ r s) ∧
    (¬ClassTest.criterion τ r s → ∃ ω : ℝ, ∃ _a : Assumptions ω τ 1 r s,
      ¬ LinearLaw ω (r-s) (fun N t => actualJ ω r s N (fun _ => True) t) ∧
        ClassDiverges ω r s) := by
  have hp (hc : ClassTest.criterion τ r s) (γ : ℝ) (hγ : 0 < γ) :
      UniformLinear τ γ r s := class_positive hγ hc (he γ hγ)
  have hn (hf : ¬ ClassTest.criterion τ r s) :=
    class_negative ht hr hs ha hf (he 1 zero_lt_one)
  refine ⟨⟨?_, ?_⟩, hp, hn⟩
  · intro hc ω γ a
    exact class_fixed_of_uniform (hp hc γ a.pos) a
  · intro hall
    by_contra hc
    obtain ⟨ω,a,hnLaw,_⟩ := hn hc
    exact hnLaw (hall a)

end KAM.II
