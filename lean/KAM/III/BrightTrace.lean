import KAM.III.BrightLayer

/-! Exact decomposition of the physical cell trace into the retained arcs. -/
noncomputable section
namespace KAM.III.Bright
open Set Finset KAM.II.Packet

theorem Layer.sum_trace {P T M C : ℝ} {U : ℕ} {g A : ℝ → ℝ}
    (layer : Layer P U T g A M C) (H : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    (∑ I ∈ layer.arcs, I.trace A H n x) =
      Cells.clip (Cells.node U n) (Cells.step U+Cells.node U n)
        (fun y => (A (y-Cells.node U n):ℂ)*waveR (H y)) x := by
  classical
  let u := x-Cells.node U n
  let Z := (A u:ℂ)*waveR (H x)
  have he (I : Cells.Arc U) :
      I.trace A H n x = (arcSet I).indicator (fun _ => Z) u := by
    unfold Cells.Arc.trace Cells.clip
    have him : x ∈ Ioc (I.left+Cells.node U n) (I.right+Cells.node U n) ↔ u ∈ arcSet I := by
      change (_ < x ∧ x ≤ _) ↔ (I.left < u ∧ u ≤ I.right)
      dsimp [u]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
    by_cases hh : u ∈ arcSet I
    · rw [indicator_of_mem (him.mpr hh),indicator_of_mem hh]
    · rw [indicator_of_notMem (fun h => hh (him.mp h)),indicator_of_notMem hh]
  have hcell : x ∈ Ioc (Cells.node U n) (Cells.step U+Cells.node U n) ↔
      u ∈ Ioc (0:ℝ) (Cells.step U) := by
    change (_ < x ∧ x ≤ _) ↔ (0 < u ∧ u ≤ Cells.step U)
    dsimp [u]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
  by_cases hu : u ∈ Ioc (0:ℝ) (Cells.step U)
  · rw [Cells.clip,indicator_of_mem (hcell.mpr hu)]
    change _ = Z
    by_cases hA : A u = 0
    · have hZ : Z = 0 := by simp [Z,hA]
      rw [hZ]
      apply sum_eq_zero
      intro I _
      rw [he]
      simp [hZ]
    obtain ⟨I,hI,huI⟩ := layer.covers u hu hA
    rw [sum_eq_single_of_mem I hI]
    · rw [he,indicator_of_mem huI]
    · intro J hJ hJI
      rw [he,indicator_of_notMem]
      exact fun huJ => Set.disjoint_left.mp (layer.disjoint J hJ I hI hJI) huJ huI
  · rw [Cells.clip,indicator_of_notMem (fun h => hu (hcell.mp h))]
    apply sum_eq_zero
    intro I _
    rw [he,indicator_of_notMem]
    exact fun hh => hu ⟨I.start.trans_lt hh.1,hh.2.trans I.last⟩

end KAM.III.Bright
