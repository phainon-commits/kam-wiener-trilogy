import KAM.III.RationalRegularGroup

noncomputable section
namespace KAM.III
open Classical Finset Set Polynomial KAM.I.Strip

theorem rational_regular_group_exact {P U D ν b : ℕ} {r : ℤ}
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < (U:ℝ)) (hν : ν∈Finset.Ico 1 D)
    (I : Cells.Arc U) (a : ℝ → ℝ) (u v Jd : Seq) (L R w T ell : ℝ) (i : Fin 8) (z : ℝ) (g : ℤ×ℤ)
    {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    (part : RationalBandPartition p B t Q (rationalPlanCuts P U p) (fun n : ℤ => (n:ℝ)/U) 0 r)
    (hr : r=(U:ℤ)-1)
    (hQ : ∀ j∈rationalGroupShifts P U ν R w T ell i g, rationalLabel ν j ∈ Q)
    (hBand : ∀ j∈rationalGroupShifts P U ν R w T ell i g,
      ∀ n ∈ Cells.pairs (Cells.mask P U b (slowClass P p U) i) ν,
      let s := Cells.shift P U ν j
      rationalSlopeMask u v U ν n s (rationalFinalEta P U T ell w i ν j) rationalCutoff z*
        rationalNearKernel I a (Flow.liftJet u 0) v 0 Jd L ν n s z ≠ 0 →
          |p.eval ((n:ℝ)/U)-B (rationalLabel ν j)| ≤ t) :
    let S := rationalGroupLags P U D R w T ell i g (part.parts.image Prod.fst)
    let β := (rationalPlanLedger P w ell g ν).betaExp
    rationalRegularGroup (P:=P) (ν:=ν) I a u v Jd L R w T ell i b z g p B t =
      ∑ q ∈ S.filter (fun q => q.1=ν),
        let s := Cells.shift P U ν (rationalLabelIndex ν q.2)
        let c := if z/(U:ℝ)∈I.overlap s then (a (z+(U:ℝ)*s):ℂ)*a z else 0
        ∑ k ∈ part.parts.filter (fun k => rationalBlockOwner P (part.lo k)=b ∧
          k.1=q.2 ∧ slowClass P p U (part.lo k)=i ∧ part.lo k≤rationalPieceLast part ν k),
          c*rationalIntervalValue u v Jd rationalCutoff P U ν z s L
            ((part.lo k:ℝ)/U) ((rationalPieceLast part ν k:ℝ)/U) β := by
  let V := rationalGroupShifts P U ν R w T ell i g
  let S := rationalGroupLags P U D R w T ell i g (part.parts.image Prod.fst)
  let W := Cells.pairs (Cells.mask P U b (slowClass P p U) i) ν
  let K (j n : ℤ) :=
    rationalSlopeMask u v U ν n (Cells.shift P U ν j)
        (rationalFinalEta P U T ell w i ν j) rationalCutoff z *
      rationalNearKernel I a (Flow.liftJet u 0) v 0 Jd L ν n (Cells.shift P U ν j) z
  let H j := ∑ n ∈ W.filter (fun n : ℤ => (n:ℝ)/U ∉ rationalBandGridCuts p (B (rationalLabel ν j)) t
      (rationalPlanCuts P U p) ∧ rationalSameRank (U:=U) (rationalPlanCuts P U p) ν n), K j n
  have hRoute j (hj : j∈V) :=
    rational_regular_label_route (ν:=ν) (b:=b) (i:=i) hP hU part hr (hQ j hj)
      (K j) (hBand j hj)
  have hSplit : (∑ j ∈ V, H j)=(∑ j ∈ V.filter (fun j => rationalLabel ν j ∈ part.parts.image Prod.fst), H j) := by
    symm
    apply sum_subset (filter_subset ..)
    intro j hj hj'
    have hn : rationalLabel ν j ∉ part.parts.image Prod.fst := fun h => hj' (mem_filter.mpr ⟨hj,h⟩)
    exact (hRoute j hj).trans (by
      apply sum_eq_zero
      intro k hk
      obtain ⟨hk₀,hk₁⟩ := mem_filter.mp hk
      exact (hn (mem_image.mpr ⟨k,hk₀,hk₁⟩)).elim)
  dsimp only
  change (∑ j ∈ V, H j)=_
  rw [hSplit,rational_group_shift_label_sum hν]
  apply sum_congr rfl
  rintro ⟨l,q⟩ hq
  obtain ⟨hq₀,hl⟩ := mem_filter.mp hq
  change l=ν at hl
  subst l
  let j := rationalLabelIndex ν q
  have hM := rational_groupLags_mem.mp hq₀
  have hj : j∈V := hM.2.2.2
  have hqEq := rationalLabel_rationalLabelIndex (Finset.mem_Ico.mp hν).1 q hM.2.2.1
  have hChoice := (mem_filter.mp (mem_filter.mp hj).1).2
  have hKey := (mem_filter.mp hj).2
  have heta : rationalFinalEta P U T ell w i ν j=(P:ℝ)^(-(rationalPlanLedger P w ell g ν).betaExp) :=
    (rational_final_eta_of_regular hChoice).trans (by rw [hKey])
  refine (hRoute j hj).trans ?_
  rw [hqEq]
  let owner (k : ℚ×ℕ) := rationalBlockOwner P (part.lo k)=b ∧ slowClass P p U (part.lo k)=i
  let active (k : ℚ×ℕ) := part.lo k≤rationalPieceLast part ν k
  have hFilter : part.parts.filter (fun k => rationalBlockOwner P (part.lo k)=b ∧
      k.1=q ∧ slowClass P p U (part.lo k)=i ∧ active k) =
      (part.parts.filter (fun k => k.1=q)).filter (fun k => owner k ∧ active k) := by
    ext k
    simp only [mem_filter,owner]
    tauto
  conv_rhs => rw [hFilter,sum_filter]
  refine sum_congr rfl (fun k _ => ?_)
  by_cases hOwner : owner k
  · by_cases hActive : active k
    · simp only [owner,active] at hOwner hActive
      rw [if_pos hOwner,if_pos ⟨hOwner,hActive⟩]
      erw [← rational_grid_integer_interval (X:=(0:ℝ)) hU (part.lo k) (rationalPieceLast part ν k)]
      simp only [add_zero,K,heta]
      rw [rational_band_kernel_exact]
      split <;> first | rfl | simp
    · rw [if_pos hOwner,if_neg (fun h => hActive h.2)]
      have hEmpty : Finset.Icc (part.lo k) (rationalPieceLast part ν k)=∅ := by
        apply Finset.eq_empty_of_forall_notMem
        exact fun n hn => hActive ((Finset.mem_Icc.mp hn).1.trans (Finset.mem_Icc.mp hn).2)
      erw [hEmpty,sum_empty]
  · rw [if_neg hOwner,if_neg (fun h => hOwner h.1)]

end KAM.III
