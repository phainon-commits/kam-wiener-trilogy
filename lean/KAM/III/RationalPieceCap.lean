import KAM.III.RationalBandTrim

noncomputable section
namespace KAM.III
open Classical Finset Set Polynomial

def rationalPieceCap {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) (q : ℚ×ℕ) : ℤ :=
  let F := rationalRankFiber boundary grid (Finset.Icc l r) (cutRank boundary (grid (part.lo q)))
  if h : F.Nonempty then F.max' h else part.hi q

theorem rational_piece_cap_spec {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {U : ℝ} {l r : ℤ} (hU : 0 < U)
    (part : RationalBandPartition p B t Q boundary (fun i : ℤ => (i:ℝ)/U) l r)
    {q : ℚ×ℕ} (hq : q∈part.parts) (ν : ℕ) :
    let grid := fun i : ℤ => (i:ℝ)/U
    let F := rationalRankFiber boundary grid (Finset.Icc l r) (cutRank boundary (grid (part.lo q)))
    let R := min (part.hi q) (rationalPieceCap part q-(ν:ℤ))
    (Finset.Icc (part.lo q) (part.hi q)).filter (fun n => n+(ν:ℤ) ∈ F) =
      Finset.Icc (part.lo q) R := by
  let grid := fun i : ℤ => (i:ℝ)/U
  have hg : StrictMono grid := fun _ _ h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) hU
  let F := rationalRankFiber boundary grid (Finset.Icc l r) (cutRank boundary (grid (part.lo q)))
  have hSub := rational_band_piece_in_rank part hg hq
  have hOrder := (part.ends q hq).2.1
  have hL : part.lo q∈F := hSub (Finset.mem_Icc.mpr ⟨le_rfl,hOrder⟩)
  have hR : part.hi q∈F := hSub (Finset.mem_Icc.mpr ⟨hOrder,le_rfl⟩)
  have hne : F.Nonempty := ⟨_,hL⟩
  let A := F.min' hne
  let C := F.max' hne
  have hI : F=Finset.Icc A C := rational_rankFiber_Icc hg hne
  change (Finset.Icc (part.lo q) (part.hi q)).filter (fun n => n+(ν:ℤ) ∈ F) = _
  have hCap : rationalPieceCap part q=C := dif_pos hne
  rw [hI,hCap]
  exact rational_integer_trim_end (F.min'_le _ hL) (F.le_max' _ hR) ν

end KAM.III
