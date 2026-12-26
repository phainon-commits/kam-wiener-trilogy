import KAM.I.JetKernelBound
import KAM.I.FormalTailProfile

/-! The marked coefficient is the coefficient of the product of all
independent labels of the unique normalized Laurent solution. -/
noncomputable section
namespace KAM.I.Coeff.Laurent

theorem marked_kernel {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ω γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ),
      ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : Fin n → ℤ), (∀ i, k i ≠ 0) →
        let P := ∏ i, |(k i : ℝ)| ^ (labelExponent τ n)
        let U := physicalTop ω (rotationUnit_nonresonant hd hγ) k
        ‖U‖ ≤ C*(γ⁻¹)^(2*n)*P ∧ ‖U‖ ≤ D*Strip.phi ω (2*τ) (largestMode k)*P := by
  obtain ⟨C,hC,h⟩ := physicalTop_bound (n := n) hτ
  refine ⟨C,hC,?_⟩
  intro ω γ hγ hd
  obtain ⟨D,hD,g⟩ := physicalTop_tail_bound hτ hγ hd n
  refine ⟨D,hD,fun k hk => ?_⟩
  have hm : 1 ≤ largestMode k := (mode_abs_one (hk ⟨0,hn⟩)).trans (label_le_largestMode k _)
  have u := g k
  rw [physicalTail_eq_phi hγ hd hm] at u
  simpa only [Wiener.weight,max_eq_right (mode_abs_one (hk _))] using And.intro (h hγ hd k) u

end KAM.I.Coeff.Laurent
