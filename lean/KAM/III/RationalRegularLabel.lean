import KAM.III.RationalRegularPiece
import KAM.III.RationalPieceCap

noncomputable section
namespace KAM.III
open Classical Set Finset Polynomial

theorem rational_regular_label_route {P U ν b : ℕ} {r : ℤ}
    {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ} {i : Fin 8}
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ))
    (part : RationalBandPartition p B t Q (rationalPlanCuts P U p) (fun n : ℤ => (n:ℝ)/U) 0 r)
    (hr : r=(U:ℤ)-1) {q : ℚ} (hq : q∈Q) (f : ℤ → ℂ)
    (hSupport : ∀ n ∈ Cells.pairs (Cells.mask P U b (slowClass P p U) i) ν,
      f n ≠ 0 → |p.eval ((n:ℝ)/U)-B q| ≤ t) :
    let boundary := rationalPlanCuts P U p
    let grid := fun n : ℤ => (n:ℝ)/U
    let M := Cells.pairs (Cells.mask P U b (slowClass P p U) i) ν
    let S := M.filter (fun n => grid n ∉ rationalBandGridCuts p (B q) t boundary ∧
      rationalSameRank (U:=U) boundary ν n)
    (∑ n ∈ S, f n) =
      ∑ k ∈ part.parts.filter (fun k => k.1=q),
        if rationalBlockOwner P (part.lo k)=b ∧ slowClass P p U (part.lo k)=i then
          ∑ n ∈ Finset.Icc (part.lo k) (min (part.hi k) (rationalPieceCap part k-(ν:ℤ))), f n
        else 0 := by
  let boundary := rationalPlanCuts P U p
  let grid := fun n : ℤ => (n:ℝ)/U
  let M := Cells.pairs (Cells.mask P U b (slowClass P p U) i) ν
  let R n := n ∈ M ∧ rationalSameRank (U:=U) boundary ν n
  let S := M.filter (fun n => grid n ∉ rationalBandGridCuts p (B q) t boundary ∧
    rationalSameRank (U:=U) boundary ν n)
  let S' := ((Finset.Icc 0 r).filter
    (fun n => grid n ∉ rationalBandGridCuts p (B q) t boundary ∧ |p.eval (grid n)-B q| ≤ t)).filter R
  have hM : M ⊆ Cells.cells U := fun n hn =>
    Cells.portion_subset P U b (mem_filter.mp (mem_filter.mp hn).1).1
  have hEq : (∑ n ∈ S, f n)=(∑ n ∈ S', f n) := by
    symm
    refine sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
    · obtain ⟨hBase,hnM,hnR⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnM,(mem_filter.mp hBase).2.1,hnR⟩
    · obtain ⟨hnM,hnCuts,hnR⟩ := mem_filter.mp hn
      by_contra hf
      have H₀ := hSupport n hnM hf
      have H₁ := Finset.mem_Ico.mp (hM hnM)
      have hG : n∈Finset.Icc (0:ℤ) r := Finset.mem_Icc.mpr (by omega)
      exact hn' (mem_filter.mpr ⟨mem_filter.mpr ⟨hG,hnCuts,H₀⟩,hnM,hnR⟩)
  change (∑ n ∈ S, f n)=_
  have hS' : S'=((Finset.Icc 0 r).filter
      (fun n : ℤ => (n:ℝ)/U ∉ rationalBandGridCuts p (B q) t (rationalPlanCuts P U p) ∧
        |p.eval ((n:ℝ)/U)-B q| ≤ t)).filter R := by
    ext n
    simp only [S',mem_filter,grid,boundary]
  rw [hEq,hS']
  classical
  convert (part.filtered_regular_sum hq R f).trans ?_ using 1
  · exact sum_congr (by ext n; simp only [mem_filter]) (fun _ _ => rfl)
  refine sum_congr rfl (fun k hk => ?_)
  have hk₀ := (mem_filter.mp hk).1
  simp only [R,M,boundary,rational_regular_piece_filter hP hU part hr hk₀]
  by_cases hK : rationalBlockOwner P (part.lo k)=b ∧ slowClass P p U (part.lo k)=i
  · rw [if_pos hK,if_pos hK,rational_piece_cap_spec hU part hk₀]
  · rw [if_neg hK,if_neg hK,sum_empty]

end KAM.III
