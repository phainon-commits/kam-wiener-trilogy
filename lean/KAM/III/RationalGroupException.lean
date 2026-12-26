import KAM.III.RationalFinalAtom
import KAM.III.RationalRegularGroup
import KAM.III.RationalBlockException
import KAM.III.RationalBoundaryCross

noncomputable section
namespace KAM.III
open Classical Finset Set KAM.I.Strip Polynomial

private theorem band_or_boundary_mem_exceptional
    (p : ℝ[X]) (B : ℚ → ℝ) (t : ℝ) (Q : Finset ℚ) (C : Finset ℝ)
    (grid : ℤ → ℝ) (S : Finset ℤ) {n : ℤ} {q : ℚ}
    (hn : n ∈ S) (hq : q ∈ Q) (hCut : grid n ∈ rationalBandGridCuts p (B q) t C) :
    n ∈ exceptionalSlowSites p B t Q C grid S := by
  refine Finset.mem_filter.mpr ⟨hn,?_⟩
  have h : grid n ∈ rationalBandCuts p (B q) t ∪ C := hCut
  rcases Finset.mem_union.mp h with hband | hC
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hband⟩)
  · exact Finset.mem_union_left _ hC

set_option maxHeartbeats 800000 in
theorem rational_group_exception_bound {P U ν : ℕ} (I : Cells.Arc U) {a : ℝ → ℝ}
    {u v Jd : Seq} {L R w T ell : ℝ} (i : Fin 8) (z : ℝ) (g : ℤ×ℤ)
    (p : ℝ[X]) (B : ℚ → ℝ) (t : ℝ) (Q : Finset ℚ)
    (hU : 0 < U) (ha : ∀ x, |a x| ≤ 1) (hχ : ∀ x, |rationalCutoff x| ≤ 1)
    (hQ : ∀ j∈rationalGroupShifts P U ν R w T ell i g, rationalLabel ν j∈Q)
    (hSingle : ∀ n j k, rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z j n ≠ 0 →
      rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z k n ≠ 0 → j=k) :
    let boundary := rationalPlanCuts P U p
    let grid := fun n : ℤ => (n:ℝ)/U
    let E := exceptionalSlowSites p B t Q boundary grid (Cells.cells U)
    let F := (Cells.cells U).filter (fun n => ¬rationalSameRank (U:=U) boundary ν n)
    (∑ b ∈ Cells.blocks P U,
      ‖rationalFinalGroup (Cells.plan P id (slowClass P p U) i (I,b))
          a u v Jd P ν L R w T ell i z g-
        rationalRegularGroup (P:=P) (ν:=ν) I a u v Jd L R w T ell i b z g p B t‖) ≤
      (E.card:ℝ)/U+(F.card:ℝ)/U := by
  let C := rationalPlanCuts P U p
  let grid := fun n : ℤ => (n:ℝ)/U
  let E := exceptionalSlowSites p B t Q C grid (Cells.cells U)
  let F := (Cells.cells U).filter (fun n => ¬rationalSameRank (U:=U) C ν n)
  let J := rationalGroupShifts P U ν R w T ell i g
  let f := rationalFinalAtom (P:=P) (ν:=ν) I a u v Jd L w T ell i z
  let M b := Cells.pairs (Cells.mask P U b (slowClass P p U) i) ν
  let good (j n : ℤ) := grid n ∉ rationalBandGridCuts p (B (rationalLabel ν j)) t C ∧
    rationalSameRank (U:=U) C ν n
  let K (b : ℕ) (j n : ℤ) := if j∈J ∧ n∈M b ∧ ¬good j n then f j n else 0
  have hEq b : (∑ j ∈ J, ∑ n ∈ M b, f j n)-(∑ j ∈ J, ∑ n ∈ (M b).filter (good j), f j n) =
      ∑ j ∈ J, ∑ n ∈ M b, K b j n := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun j hj => ?_)
    rw [← sum_filter_add_sum_filter_not (M b) (good j) (f j)]
    simp only [add_sub_cancel_left]
    rw [sum_filter]
    exact sum_congr rfl (fun n hn => by simp only [K,hj,hn,true_and])
  have hK b j n (hne : K b j n ≠ 0) : f j n ≠ 0 := by
    intro h
    exact hne (by simp only [K,h,ite_self])
  have hBound b j n : ‖K b j n‖ ≤ 1/(U:ℝ) := by
    unfold K
    split
    · exact rational_final_atom_norm (P:=P) (ν:=ν) (L:=L) (w:=w) (T:=T) (ell:=ell)
        (u:=u) (v:=v) (Jd:=Jd) I i z j n (Nat.cast_pos.mpr hU) ha hχ
    · exact (norm_zero : ‖(0:ℂ)‖=0).trans_le (by positivity)
  have hZero b j n (hn : n ∉ E∪F) : K b j n=0 := by
    unfold K
    split
    · rename_i H
      obtain ⟨hj,hnM,hnG⟩ := H
      have hnCells := Cells.portion_subset P U b (mem_filter.mp (mem_filter.mp hnM).1).1
      have hR : rationalSameRank (U:=U) C ν n := by
        by_contra hbad
        have hnF : n ∈ F := Finset.mem_filter.mpr ⟨hnCells,hbad⟩
        exact hn (Finset.mem_union_right E hnF)
      have hCut : grid n ∈ rationalBandGridCuts p (B (rationalLabel ν j)) t C := by
        by_contra hnCut
        exact hnG ⟨hnCut,hR⟩
      have hnE : n ∈ E :=
        band_or_boundary_mem_exceptional p B t Q C grid (Cells.cells U) hnCells (hQ j hj) hCut
      exact False.elim (hn (Finset.mem_union_left F hnE))
    · rfl
  have hCharge := rational_block_exception_charge (P:=P) (ν:=ν) (slowClass P p U) i
    J (E∪F) hU K hBound hZero (fun b n j _ k _ hj hk => hSingle n j k (hK b j n hj) (hK b k n hk))
  change (∑ b ∈ Cells.blocks P U,
    ‖(∑ j ∈ J, ∑ n ∈ M b, f j n)-(∑ j ∈ J, ∑ n ∈ (M b).filter (good j), f j n)‖) ≤ _
  simp only [hEq]
  exact hCharge.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le E F))
    (Nat.cast_nonneg _)).trans_eq (by push_cast; ring))

end KAM.III
