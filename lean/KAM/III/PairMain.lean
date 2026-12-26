import KAM.III.PairUpper

noncomputable section
namespace KAM.III
open KAM.I KAM.II Filter

/-- All-cutoff comparison for every rotation with the prescribed sparse
pairs. The analytic central projection estimate is the only input. -/
theorem th_paper_main_of_central {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (hc : CentralThin h) :
    (∀ N : ℕ, rho ω r N ≤ 2^r*envelope hw ((N:ℝ)+1) 0 ∧
      envelope hw ((N:ℝ)+1) 0 ≤ CF.tailCost r*rho ω r N) ∧
    (∃ η A : ℝ, 0 < η ∧ 0 < A ∧ ∀ N : ℕ, ∀ t : ℝ, 0 < t → t ≤ η →
      t*envelope hw ((N:ℝ)+1) t ≤ A*actualJ ω r 0 N (Sparse 1) t ∧
      actualJ ω r 0 N (Sparse 1) t ≤ actualJ ω r 0 N (fun _ => True) t ∧
      actualJ ω r 0 N (fun _ => True) t ≤ actualB ω r 0 N (fun _ => True) t ∧
      actualB ω r 0 N (fun _ => True) t ≤ A*(t*envelope hw ((N:ℝ)+1) t)) := by
  refine ⟨h.rho_envelope,?_⟩
  obtain ⟨u,C₀,hu,hC₀,hc⟩ := hc
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hc
  obtain ⟨t₀,C,U,D,ht₀,_,hD,hArith⟩ :=
    arithmetic_common (by norm_num : (1:ℝ)≤2) (by norm_num : (0:ℝ)<1)
      (by norm_num [r] : (2:ℝ)*2+1≤r) (le_refl (0:ℝ))
  let η := min t₀ (min u (1/4:ℝ))
  let A₁ := SparsePairs.lowerCompare*projectionCost 1 r 0 D
  let A₂ := h.upperCompare J C₀
  have hA₁ : 0 < A₁ := mul_pos SparsePairs.lowerCompare_pos (projectionCost_pos 1 r 0 hD)
  have hA₂ := h.upperCompare_pos J C₀
  refine ⟨η,max A₁ A₂,by unfold η; positivity,hA₁.trans_le (le_max_left _ _),?_⟩
  intro N t ht htη
  have htS := htη.trans (min_le_left _ _)
  have htu := htη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht' := htη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have a := hArith h.data ht htS
  let w := window hw N
  have hb := (a.base w (ok := Sparse 1) (fun _ hg => hg)).1
  simp only [sub_zero] at hb
  have hL := h.envelope_lower_compare w ht.le ht'
  have hJpos : 0 ≤ actualJ ω r 0 N (Sparse 1) t := by
    have hp := w.envelope_pos h.data t (w.baseWeight r)
    rw [sub_zero] at hp
    exact (pos_of_mul_pos_right ((mul_pos ht hp).trans_le hb)
      (projectionCost_pos 1 r 0 hD).le).le
  have hHigh := h.upper_risk hC₀ htu ht' hJ a w
  have hpE : 0 ≤ t*envelope hw ((N:ℝ)+1) t := by
    have hpos := h.envelope_rho_lower N ht.le ht'
    have hp : 0 < rho ω r N := by simpa using h.data.rho_pos N
    exact mul_nonneg ht.le (pos_of_mul_pos_right (hp.trans_le hpos) (by positivity)).le
  refine ⟨?_,actualJ_sparse_le a,(a.costs w (ok := fun _ => True) trivial).2.1,
    hHigh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpE)⟩
  calc
    _ ≤ t*(SparsePairs.lowerCompare*w.envelope r t (w.baseWeight r)) :=
      mul_le_mul_of_nonneg_left hL ht.le
    _ = SparsePairs.lowerCompare*(t*w.envelope r t (w.baseWeight r)) := by ring
    _ ≤ SparsePairs.lowerCompare*(projectionCost 1 r 0 D*actualJ ω r 0 N (Sparse 1) t) :=
      mul_le_mul_of_nonneg_left hb SparsePairs.lowerCompare_pos.le
    _ = A₁*actualJ ω r 0 N (Sparse 1) t := by unfold A₁; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hJpos

end KAM.III
