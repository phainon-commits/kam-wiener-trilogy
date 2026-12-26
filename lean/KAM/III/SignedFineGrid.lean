import KAM.III.SignedFinePair
import KAM.III.SignedCorrelation
import KAM.III.SignedOne

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set

def physicalGrid (U X₀ l r : ℝ) : Finset ℤ :=
  Finset.Icc ⌈U*(l-X₀)⌉ ⌊U*(r-X₀)⌋

theorem mem_physicalGrid {U X₀ l r : ℝ} (hU : 0 < U) (i : ℤ) :
    i ∈ physicalGrid U X₀ l r ↔ (i:ℝ)/U+X₀ ∈ Icc l r := by
  unfold physicalGrid
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  constructor
  · rintro ⟨hl,hr⟩
    have hl' : l-X₀ ≤ (i:ℝ)/U := (le_div_iff₀ hU).2 (by linarith only [hl])
    have hr' : (i:ℝ)/U ≤ r-X₀ := (div_le_iff₀ hU).2 (by linarith only [hr])
    exact ⟨by linarith,by linarith⟩
  · intro h
    exact ⟨by linarith only [(le_div_iff₀ hU).1 (show l-X₀ ≤ (i:ℝ)/U by linarith [h.1])],
      by linarith only [(div_le_iff₀ hU).1 (show (i:ℝ)/U ≤ r-X₀ by linarith [h.2])]⟩

theorem physicalGrid_overlap {U X₀ l r : ℝ} (hU : 0 < U) (d : ℤ) :
    let θ := (d:ℝ)/U
    (physicalGrid U X₀ l r).filter (fun i => i+d ∈ physicalGrid U X₀ l r) =
      physicalGrid U X₀ (max l (l-θ)) (min r (r-θ)) := by
  classical
  dsimp only
  ext i
  rw [mem_filter,mem_physicalGrid hU,mem_physicalGrid hU,mem_physicalGrid hU]
  rw [show ((i+d:ℤ):ℝ)/U+X₀=(i:ℝ)/U+X₀+(d:ℝ)/U by push_cast; ring]
  rw [Set.mem_Icc,Set.mem_Icc,Set.mem_Icc,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨⟨h₁,by linarith⟩,⟨h₂,by linarith⟩⟩
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨⟨h₁,h₃⟩,⟨by linarith,by linarith⟩⟩

theorem physicalGrid_card {U X₀ l r : ℝ} (hU : 0 < U) (hlr : l ≤ r) :
    ((physicalGrid U X₀ l r).card:ℝ)/U ≤ r-l+1/U := by
  apply (div_le_iff₀ hU).2
  refine (integer_grid_card (s := physicalGrid U X₀ l r) (D := U*(r-l)) (by positivity)
    (fun i hi j hj => ?_)).trans_eq ?_
  · have h₁ := (mem_physicalGrid hU i).1 hi
    have h₂ := (mem_physicalGrid hU j).1 hj
    have H : |(i:ℝ)/U-(j:ℝ)/U| ≤ r-l := abs_le.mpr
      ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
    rwa [← sub_div,abs_div,abs_of_pos hU,div_le_iff₀ hU,mul_comm] at H
  · field_simp [hU.ne']

theorem signedPairConstant_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ signedPairConstant M := by
  unfold signedPairConstant signedPairBudgetConstant signedDegreeConstant signedLogConstant
  have := Real.log_pos (by norm_num : (1:ℝ)<2)
  have := Real.log_nonneg (by norm_num : (1:ℝ)≤8)
  have H : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
  positivity

theorem correlation_grid_shift {U X₀ l r : ℝ} (hU : 0 < U) (u : Strip.Seq)
    (χ : ℝ → ℝ) (P μ β δ ψ₁ ψ₂ L : ℝ) (d : ℤ) :
    let s := physicalGrid U X₀ l r
    let θ := (d:ℝ)/U
    let grid := fun n : ℤ => (n:ℝ)/U+X₀
    let a := fun n : ℤ => physicalMask χ u P U μ β δ ψ₁ ψ₂ 1 (grid n)
    let phase := signedPhase L δ (Shell.realLift u) (Shell.realLift u)
    cellCorrelation (weightedCell s a (fun n => phase (grid n))) s d =
      ∑ n ∈ physicalGrid U X₀ (max l (l-θ)) (min r (r-θ)),
        (paperFineProduct χ u P U μ β δ ψ₁ ψ₂ 1 θ (grid n):ℂ)*
          signedWave (signedDifference θ phase (grid n)) := by
  dsimp only
  rw [weightedCell_correlation,physicalGrid_overlap hU]
  refine sum_congr rfl fun i _ => ?_
  have he : ((i+d:ℤ):ℝ)/U+X₀=(i:ℝ)/U+X₀+(d:ℝ)/U := by push_cast; ring
  rw [he]
  unfold paperFineProduct signedDifference
  congr 2
  exact mul_comm _ _

end KAM.III
