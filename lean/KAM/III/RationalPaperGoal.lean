import KAM.III.RationalCellBridge
import KAM.III.RationalPointwise

noncomputable section
namespace KAM.III
open Set Finset MeasureTheory

theorem paper_goal_cell_groups {ι κ : Type*} {D P : ℕ} {w C₀ C₁ : ℝ}
    (hD : 0 < D) (hP : 0 < P) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (νs : Finset ℕ) (blocks : Finset ι) (groups : Finset κ) (S : ι → Finset ℤ)
    (A : ι → ℤ → ℝ → ℂ)
    (f : ℕ → ι → ℝ → ℂ) (oscillatoryError : ℕ → ℝ)
    (parts : κ → ℕ → ι → ℝ → ℂ) (discard : ℕ → ι → ℝ → ℝ)
    (hInt : ∀ ν ∈ νs, ∀ i ∈ blocks, IntervalIntegrable (f ν i) volume 0 1)
    (hCorr : ∀ ν ∈ νs, (∑ i ∈ blocks, ‖Cells.signed (Cells.step P) (S i) (A i) ν‖) ≤
      oscillatoryError ν+∑ i ∈ blocks, ‖∫ z in (0:ℝ)..1, f ν i z‖)
    (hErr : (∑ ν ∈ νs, oscillatoryError ν)/(D:ℝ) ≤ C₀*(P:ℝ)^(-w-0.00012))
    (hDec : ∀ z ∈ Icc (0:ℝ) 1, ∀ ν ∈ νs, ∀ i ∈ blocks,
      ‖f ν i z‖ ≤ discard ν i z+‖∑ g ∈ groups, parts g ν i z‖)
    (hDiscard : ∀ z ∈ Icc (0:ℝ) 1, (∑ ν ∈ νs, ∑ i ∈ blocks, discard ν i z)/(D:ℝ) ≤
      C₁*(P:ℝ)^(-w-0.00012))
    (hGroups : (groups.card:ℝ) ≤ C₁*(1+Real.log P)^2)
    (hPerGroup : ∀ z ∈ Icc (0:ℝ) 1, ∀ g ∈ groups,
      (∑ ν ∈ νs, ∑ i ∈ blocks, ‖parts g ν i z‖)/(D:ℝ) ≤
        C₁*(P:ℝ)^(-w-0.00020)) :
    (∑ ν ∈ νs, ∑ i ∈ blocks, ‖Cells.signed (Cells.step P) (S i) (A i) ν‖)/(D:ℝ) ≤
      (C₀+C₁+C₁^2*(1+4/(0.00020:ℝ))^2)*(P:ℝ)^(-w-0.00008) := by
  have hp : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr hP
  have H := paper_goal_cells hD hP hC₀ νs blocks S A f oscillatoryError hInt hCorr hErr
    (fun z hz => paper_pointwise_grouped hD hp hC₁ νs blocks groups (fun g ν i => parts g ν i z)
      (fun ν i => f ν i z) (fun ν i => discard ν i z) (hDec z hz) (hDiscard z hz)
      le_rfl hGroups (hPerGroup z hz))
  exact H.trans_eq (by ring)

end KAM.III
