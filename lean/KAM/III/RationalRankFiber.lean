import KAM.III.RationalBlockCuts
import KAM.III.RationalIntegerTrim
import KAM.III.RationalClassError

noncomputable section
namespace KAM.III
open Set Finset Polynomial

def rationalRankFiber (Q : Finset ℝ) (grid : ℤ → ℝ) (S : Finset ℤ) (k : ℕ) : Finset ℤ :=
  S.filter fun n => grid n ∉ Q ∧ cutRank Q (grid n)=k

theorem rational_rankFiber_Icc {Q : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ} {k : ℕ}
    (hgrid : StrictMono grid) (h : (rationalRankFiber Q grid (Finset.Icc l r) k).Nonempty) :
    let F := rationalRankFiber Q grid (Finset.Icc l r) k
    F=Finset.Icc (F.min' h) (F.max' h) := by
  let F := rationalRankFiber Q grid (Finset.Icc l r) k
  let a := F.min' h
  let b := F.max' h
  change F=Finset.Icc a b
  have ha := F.min'_mem h
  have hb := F.max'_mem h
  obtain ⟨ha₀,haQ,haRank⟩ := mem_filter.mp ha
  obtain ⟨hb₀,hbQ,hbRank⟩ := mem_filter.mp hb
  have hOrder : a ≤ b := F.min'_le _ hb
  have hcuts := cutRank_interval (hgrid.monotone hOrder) (haRank.trans hbRank.symm) hbQ
  ext n
  constructor
  · intro hn
    exact Finset.mem_Icc.mpr ⟨F.min'_le n hn,F.le_max' n hn⟩
  · intro hn
    have hN := Finset.mem_Icc.mp hn
    have hLo := hgrid.monotone hN.1
    have hHi := hgrid.monotone hN.2
    refine mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp ha₀).1.trans hN.1,hN.2.trans (Finset.mem_Icc.mp hb₀).2⟩,
      hcuts (grid n) ⟨hLo,hHi⟩,?_⟩
    exact le_antisymm ((cutRank_mono Q hHi).trans (le_of_eq hbRank))
      ((le_of_eq haRank.symm).trans (cutRank_mono Q hLo))

theorem rational_plan_band_rank_constant {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r n m : ℤ}
    (part : RationalBandPartition p B t Q boundary grid l r) (hg : StrictMono grid)
    {q : ℚ×ℕ} (hq : q∈part.parts) (hn : n∈Finset.Icc (part.lo q) (part.hi q))
    (hm : m∈Finset.Icc (part.lo q) (part.hi q)) :
    cutRank boundary (grid n)=cutRank boundary (grid m) := by
  have H (i : ℤ) (hi : i∈Finset.Icc (part.lo q) (part.hi q)) :
      grid i∈Icc (grid (part.lo q)) (grid (part.hi q)) :=
    ⟨hg.monotone (Finset.mem_Icc.mp hi).1,hg.monotone (Finset.mem_Icc.mp hi).2⟩
  have hNC (i : ℤ) (hi : i∈Finset.Icc (part.lo q) (part.hi q)) :
      cutRank boundary (grid i)=cutRank boundary (grid (part.lo q)) := by
    by_contra hs
    obtain ⟨c,hc,hc₀,hc₁⟩ :=
      cutRank_shift_hit (H i hi).1 (Ne.symm hs)
    exact (part.band q hq c ⟨hc₀,hc₁.le.trans (H i hi).2⟩).2 hc
  rw [hNC n hn,hNC m hm]

end KAM.III
