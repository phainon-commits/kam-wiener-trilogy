import KAM.III.RationalRankMask

noncomputable section
namespace KAM.III
open Classical Set Finset Polynomial

def rationalSameRank {U : ℕ} (boundary : Finset ℝ) (ν : ℕ) (n : ℤ) : Prop :=
  let x := (n:ℝ)/U
  let y := ((n+(ν:ℤ):ℤ):ℝ)/U
  y ∉ boundary ∧ cutRank boundary x=cutRank boundary y

theorem rational_regular_piece_filter {P U ν b : ℕ} {r : ℤ}
    {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ} {c : Fin 8}
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ))
    (part : RationalBandPartition p B t Q (rationalPlanCuts P U p) (fun n : ℤ => (n:ℝ)/U) 0 r)
    (hr : r=(U:ℤ)-1) {q : ℚ×ℕ} (hq : q∈part.parts) :
    let boundary := rationalPlanCuts P U p
    let grid := fun n : ℤ => (n:ℝ)/U
    let mask := Cells.pairs (Cells.mask P U b (slowClass P p U) c) ν
    let F := rationalRankFiber boundary grid (Finset.Icc 0 r) (cutRank boundary (grid (part.lo q)))
    let S := Finset.Icc (part.lo q) (part.hi q)
    (S.filter fun n => n ∈ mask ∧ rationalSameRank (U:=U) boundary ν n) =
      if rationalBlockOwner P (part.lo q)=b ∧ slowClass P p U (part.lo q)=c then
        S.filter fun n => n+(ν:ℤ) ∈ F
      else ∅ := by
  let boundary := rationalPlanCuts P U p
  let grid := fun n : ℤ => (n:ℝ)/U
  let mask := Cells.pairs (Cells.mask P U b (slowClass P p U) c) ν
  let F := rationalRankFiber boundary grid (Finset.Icc 0 r) (cutRank boundary (grid (part.lo q)))
  let S := Finset.Icc (part.lo q) (part.hi q)
  have hGrid : StrictMono grid := fun _ _ h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) hU
  have hSub : S⊆F := rational_band_piece_in_rank part hGrid hq
  have hS (n : ℤ) (hn : n∈F) : n∈Cells.cells U := by
    have H := Finset.mem_Icc.mp (mem_filter.mp hn).1
    exact Finset.mem_Ico.mpr (by omega)
  have hCell (n : ℤ) (hn : n∈Cells.cells U) : n∈Finset.Icc 0 r := by
    have H := Finset.mem_Ico.mp hn
    exact Finset.mem_Icc.mpr (by omega)
  have hpLo : part.lo q∈F := hSub (Finset.mem_Icc.mpr ⟨le_rfl,(part.ends q hq).2.1⟩)
  have hMem (n : ℤ) (hn : n∈F) :
      n∈Cells.mask P U (rationalBlockOwner P (part.lo q)) (slowClass P p U)
        (slowClass P p U (part.lo q)) := by
    have H := (mem_filter.mp hn).2
    have H' := (mem_filter.mp hpLo).2
    exact rational_rank_mask_mem hP hU (hS n hn) (hS (part.lo q) hpLo) H.1 H'.1 (H.2.trans H'.2.symm)
  have hInv (n : ℤ) (hn : n∈F) (hnm : n∈Cells.mask P U b (slowClass P p U) c) :
      rationalBlockOwner P (part.lo q)=b ∧ slowClass P p U (part.lo q)=c := by
    obtain ⟨hN,hC⟩ := mem_filter.mp hnm
    obtain ⟨hN',hC'⟩ := mem_filter.mp (hMem n hn)
    refine ⟨?_,hC'.symm.trans hC⟩
    by_contra hn
    exact Finset.disjoint_left.mp (Cells.portion_disjoint hn) hN' hN
  dsimp only
  by_cases hc : rationalBlockOwner P (part.lo q)=b ∧ slowClass P p U (part.lo q)=c
  · rw [if_pos hc]
    ext n
    constructor
    · rintro hn
      obtain ⟨hnS,hm,hrank⟩ := mem_filter.mp hn
      obtain ⟨hm₀,hm₁⟩ := mem_filter.mp hm
      have hnF := (mem_filter.mp (hSub hnS)).2.2
      refine mem_filter.mpr ⟨hnS,mem_filter.mpr ⟨?_,hrank.1,hrank.2.symm.trans hnF⟩⟩
      exact hCell _ (Cells.portion_subset P U b (mem_filter.mp hm₁).1)
    · intro hn
      obtain ⟨hnS,hnF⟩ := mem_filter.mp hn
      have hm₀ := hMem n (hSub hnS)
      have hm₁ := hMem (n+(ν:ℤ)) hnF
      rw [hc.1,hc.2] at hm₀ hm₁
      exact mem_filter.mpr ⟨hnS,mem_filter.mpr ⟨hm₀,hm₁⟩,
        (mem_filter.mp hnF).2.1,(mem_filter.mp (hSub hnS)).2.2.trans (mem_filter.mp hnF).2.2.symm⟩
  · rw [if_neg hc]
    apply Finset.eq_empty_of_forall_notMem
    intro n hn
    exact hc (hInv n (hSub (mem_filter.mp hn).1) (mem_filter.mp (mem_filter.mp hn).2.1).1)

end KAM.III
