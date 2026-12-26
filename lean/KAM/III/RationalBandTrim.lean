import KAM.III.RationalBandOwner

noncomputable section
namespace KAM.III
open Classical Finset Set Polynomial

theorem rational_band_piece_in_rank {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) (hg : StrictMono grid)
    {q : ℚ×ℕ} (hq : q∈part.parts) :
    Finset.Icc (part.lo q) (part.hi q) ⊆
      rationalRankFiber boundary grid (Finset.Icc l r) (cutRank boundary (grid (part.lo q))) := by
  intro n hn
  obtain ⟨h₀,h₁,h₂⟩ := part.ends q hq
  have hN := Finset.mem_Icc.mp hn
  have hLo : part.lo q ∈ Finset.Icc (part.lo q) (part.hi q) := Finset.mem_Icc.mpr ⟨le_rfl,h₁⟩
  exact mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₀.trans hN.1,hN.2.trans h₂⟩,
    (part.band q hq (grid n) ⟨hg.monotone hN.1,hg.monotone hN.2⟩).2,
    rational_plan_band_rank_constant part hg hq hn hLo⟩

theorem rational_band_piece_trim {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {U : ℝ} {l r : ℤ} (hU : 0 < U)
    (part : RationalBandPartition p B t Q boundary (fun i : ℤ => (i:ℝ)/U) l r)
    {q : ℚ×ℕ} (hq : q∈part.parts) (ν : ℕ) :
    let grid := fun i : ℤ => (i:ℝ)/U
    let F := rationalRankFiber boundary grid (Finset.Icc l r) (cutRank boundary (grid (part.lo q)))
    ∃ a : ℤ, part.hi q ≤ a ∧
      (Finset.Icc (part.lo q) (part.hi q)).filter (fun n => n+(ν:ℤ) ∈ F) =
        physicalGrid U 0 ((part.lo q:ℝ)/U) ((min (part.hi q) (a-(ν:ℤ)):ℤ)/U) := by
  let grid := fun i : ℤ => (i:ℝ)/U
  have hg : StrictMono grid := fun _ _ h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) hU
  let F := rationalRankFiber boundary grid (Finset.Icc l r) (cutRank boundary (grid (part.lo q)))
  have hSub := rational_band_piece_in_rank part hg hq
  have h₁ := (part.ends q hq).2.1
  have hL : part.lo q∈F := hSub (Finset.mem_Icc.mpr ⟨le_rfl,h₁⟩)
  have hR : part.hi q∈F := hSub (Finset.mem_Icc.mpr ⟨h₁,le_rfl⟩)
  have hne : F.Nonempty := ⟨_,hL⟩
  let A := F.min' hne
  let C := F.max' hne
  have hI : F=Finset.Icc A C := rational_rankFiber_Icc hg hne
  refine ⟨C,?_,?_⟩
  · exact F.le_max' _ hR
  · change (Finset.Icc (part.lo q) (part.hi q)).filter (fun n => n+(ν:ℤ)∈F)=_
    rw [hI]
    exact rational_integer_trim_to_physical hU (F.min'_le _ hL) (F.le_max' _ hR) ν

end KAM.III
