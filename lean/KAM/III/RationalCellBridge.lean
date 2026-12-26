import KAM.III.RationalIntegratedGoal
import KAM.III.CellPositiveLag
import KAM.III.CellFolding

noncomputable section
namespace KAM.III
open Set Finset MeasureTheory intervalIntegral

theorem paper_goal_cells {ι : Type*} {D P : ℕ} {w C₀ C₁ : ℝ}
    (hD : 0 < D) (hP : 0 < P) (hC₀ : 0 ≤ C₀)
    (νs : Finset ℕ) (blocks : Finset ι) (S : ι → Finset ℤ)
    (A : ι → ℤ → ℝ → ℂ)
    (f : ℕ → ι → ℝ → ℂ) (discard : ℕ → ℝ)
    (hInt : ∀ ν ∈ νs, ∀ i ∈ blocks, IntervalIntegrable (f ν i) volume 0 1)
    (hCorr : ∀ ν ∈ νs, (∑ i ∈ blocks, ‖Cells.signed (Cells.step P) (S i) (A i) ν‖) ≤
      discard ν+∑ i ∈ blocks, ‖∫ z in (0:ℝ)..1, f ν i z‖)
    (hErr : (∑ ν ∈ νs, discard ν)/(D:ℝ) ≤ C₀*(P:ℝ)^(-w-0.00012))
    (hGroups : ∀ z ∈ Icc (0:ℝ) 1,
      (∑ ν ∈ νs, ∑ i ∈ blocks, ‖f ν i z‖)/(D:ℝ) ≤ C₁*(P:ℝ)^(-w-0.00008)) :
    (∑ ν ∈ νs, ∑ i ∈ blocks, ‖Cells.signed (Cells.step P) (S i) (A i) ν‖)/(D:ℝ) ≤
      (C₀+C₁)*(P:ℝ)^(-w-0.00008) := by
  let corr (ν : ℕ) := (∑ i ∈ blocks, ‖Cells.signed (Cells.step P) (S i) (A i) ν‖)/(P:ℝ)
  have hp₀ : (P:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hp : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr hP
  have hc (ν : ℕ) : (P:ℝ)*corr ν=∑ i ∈ blocks, ‖Cells.signed (Cells.step P) (S i) (A i) ν‖ := by
    unfold corr
    exact mul_div_cancel₀ _ hp₀
  have H := paper_goal_integrated hD hp hC₀ νs (fun _ => blocks) f corr discard
    hInt (fun ν hν => by rw [hc]; exact hCorr ν hν) hErr hGroups
  simpa only [hc] using H

end KAM.III
