import KAM.Supplement.BandStationary
import KAM.II.PureOscillatory

/-! The oscillator's regularized derivative cost is controlled by its
number of monotonicity intervals, independently of curvature magnitude. -/
noncomputable section
namespace KAM.Supplement
open KAM.II KAM.III.Profile MeasureTheory Set

theorem band_variation_cost {z z' : ℝ → ℝ} (hz : ∀ x, HasDerivAt z (z' x) x)
    (hc : Continuous z') {δ : ℝ} (hδ : 0 < δ) (T : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b) (hT : ∀ x ∈ Ioo a b, z' x=0 → x∈T) :
    (∫ x in a..b, |z' x| / bandDenominator δ (z x)) ≤ (T.card+1:ℝ)*(Real.pi/δ) := by
  classical
  let f x := |z' x|/bandDenominator δ (z x)
  have hzc : Continuous z := continuous_iff_continuousAt.mpr (fun x => (hz x).continuousAt)
  have hf : Continuous f := hc.abs.div (continuous_const.add (hzc.pow 2)) (fun x => by
    unfold bandDenominator; positivity)
  change (∫ x in a..b, f x) ≤ _
  induction T using Finset.strongInductionOn generalizing a b with
  | _ T ih =>
    by_cases hcut : ∃ c ∈ T, c∈Ioo a b
    · obtain ⟨c,hcT,hci⟩ := hcut
      let Tl := T.filter (· < c)
      let Tr := T.filter (c < ·)
      have hl : Tl ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun e =>
        (lt_irrefl c) (Finset.mem_filter.mp (show c∈Tl from e.symm ▸ hcT)).2⟩
      have hr : Tr ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun e =>
        (lt_irrefl c) (Finset.mem_filter.mp (show c∈Tr from e.symm ▸ hcT)).2⟩
      have hL := ih Tl hl hci.1.le (fun x hx hz => Finset.mem_filter.mpr
        ⟨hT x ⟨hx.1,hx.2.trans hci.2⟩ hz,hx.2⟩)
      have hR := ih Tr hr hci.2.le (fun x hx hz => Finset.mem_filter.mpr
        ⟨hT x ⟨hci.1.trans hx.1,hx.2⟩ hz,hx.1⟩)
      have hd : Disjoint Tl Tr := Finset.disjoint_left.mpr (fun x hxl hxr =>
        (Finset.mem_filter.mp hxl).2.not_ge (Finset.mem_filter.mp hxr).2.le)
      have hsub : Tl∪Tr ⊆ T.erase c := by
        intro x hx
        rcases Finset.mem_union.mp hx with h|h
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2.ne,(Finset.mem_filter.mp h).1⟩
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2.ne',(Finset.mem_filter.mp h).1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd,Finset.card_erase_of_mem hcT] at hcard
      have hpos := Finset.card_pos.mpr ⟨c,hcT⟩
      have hCard : (Tl.card:ℝ)+Tr.card+1 ≤ T.card := by exact_mod_cast (show Tl.card+Tr.card+1 ≤ T.card by omega)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)]
      have hmul := mul_le_mul_of_nonneg_right hCard (show 0 ≤ Real.pi/δ by positivity)
      exact (add_le_add hL hR).trans (by nlinarith only [hmul])
    · have hnone : ∀ x ∈ Ioo a b, z' x ≠ 0 := fun x hx he => hcut ⟨x,hT x hx he,hx⟩
      have hsign : (∀ x ∈ Icc a b, 0 ≤ z' x) ∨ (∀ x ∈ Icc a b, z' x ≤ 0) := by
        by_contra! hh
        obtain ⟨x,hx,hxneg⟩ := hh.1
        obtain ⟨y,hy,hypos⟩ := hh.2
        rcases le_total x y with hxy|hxy
        · obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc hxy hc.continuousOn
            (show 0 ∈ Icc (z' x) (z' y) from ⟨hxneg.le,hypos.le⟩)
          have hvx : x < v := lt_of_le_of_ne hv.1 (by rintro rfl; linarith)
          have hvy : v < y := lt_of_le_of_ne hv.2 (by rintro rfl; linarith)
          exact hnone v ⟨hx.1.trans_lt hvx,hvy.trans_le hy.2⟩ hv0
        · obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc' hxy hc.continuousOn
            (show 0 ∈ Icc (z' x) (z' y) from ⟨hxneg.le,hypos.le⟩)
          have hvy : y < v := lt_of_le_of_ne hv.1 (by rintro rfl; linarith)
          have hvx : v < x := lt_of_le_of_ne hv.2 (by rintro rfl; linarith)
          exact hnone v ⟨hy.1.trans_lt hvy,hvx.trans_le hx.2⟩ hv0
      have h0 : (∫ x in a..b, f x) ≤ Real.pi/δ := by
        rcases hsign with hp|hp
        · refine le_trans (le_of_eq (intervalIntegral.integral_congr ?_))
            (Pure.arctan_primitive hz δ hδ a b hc)
          intro x hx
          rw [Set.uIcc_of_le hab] at hx
          simp only [f,bandDenominator,abs_of_nonneg (hp x hx),add_comm (δ^2)]
        · have hneg := Pure.arctan_primitive (fun x => (hz x).neg) δ hδ a b hc.neg
          refine le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) hneg
          intro x hx
          rw [Set.uIcc_of_le hab] at hx
          simp only [f,bandDenominator,abs_of_nonpos (hp x hx),Pi.neg_apply,neg_sq,add_comm (δ^2)]
      exact h0.trans (le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) T.card]))

end KAM.Supplement
