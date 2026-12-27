import KAM.Supplement.BandThirdPhase

/-! Partition only at the two threshold levels. The angle's quadratic
part can be arbitrarily large and does not enter the partition. -/
noncomputable section
namespace KAM.Supplement
open KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Set

theorem band_no_level {a b z : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hnone : ∀ x ∈ Ioo a b, g x ≠ z) :
    (∀ x ∈ Icc a b, g x ≤ z) ∨ (∀ x ∈ Icc a b, z ≤ g x) := by
  by_contra! h
  obtain ⟨x,hx,hxz⟩ := h.1
  obtain ⟨y,hy,hyz⟩ := h.2
  rcases le_total y x with hxy|hxy
  · obtain ⟨v,hv,hvz⟩ := intermediate_value_Icc hxy hg.continuousOn
      (show z∈Icc (g y) (g x) from ⟨hyz.le,hxz.le⟩)
    have hvy : y < v := lt_of_le_of_ne hv.1 (by rintro rfl; linarith)
    have hvx : v < x := lt_of_le_of_ne hv.2 (by rintro rfl; linarith)
    exact hnone v ⟨hy.1.trans_lt hvy,hvx.trans_le hx.2⟩ hvz
  · obtain ⟨v,hv,hvz⟩ := intermediate_value_Icc' hxy hg.continuousOn
      (show z∈Icc (g y) (g x) from ⟨hyz.le,hxz.le⟩)
    have hvx : x < v := lt_of_le_of_ne hv.1 (by rintro rfl; linarith)
    have hvy : v < y := lt_of_le_of_ne hv.2 (by rintro rfl; linarith)
    exact hnone v ⟨hx.1.trans_lt hvx,hvy.trans_le hy.2⟩ hvz

theorem band_osc_partition {a b η E : ℝ} (hab : a ≤ b) (_hη : 0 < η) (hE : 0 ≤ E)
    {g : ℝ → ℝ} (hg : Continuous g) {F : ℝ → ℂ} (hF : Continuous F)
    (hFu : ∀ x, ‖F x‖ ≤ 1) (T : Finset ℝ)
    (hT : ∀ x ∈ Ioo a b, g x=η ∨ g x= -η → x∈T)
    (hOsc : ∀ x y : ℝ, a ≤ x → x≤y → y≤b →
      ((∀ t ∈ Icc x y, η≤g t) ∨ (∀ t ∈ Icc x y, g t≤ -η)) →
        ‖∫ t in x..y, F t‖ ≤ E) :
    ‖∫ x in a..b, F x‖ ≤ (T.card+1:ℝ)*E+
      (∫ x in a..b, if |g x|≤η then (1:ℝ) else 0) := by
  classical
  let B := {x : ℝ | |g x|≤η}
  let G : ℝ → ℝ := Set.indicator B (fun _ => 1)
  have hm : MeasurableSet B := (isClosed_le hg.abs continuous_const).measurableSet
  have hG (x y : ℝ) : IntervalIntegrable G volume x y := by
    have h : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume x y := intervalIntegrable_const
    exact ⟨h.1.indicator hm,h.2.indicator hm⟩
  have he (x y : ℝ) (hxy : x≤y) : 0 ≤ ∫ t in x..y, G t :=
    intervalIntegral.integral_nonneg_of_forall hxy (fun t => by
      by_cases ht : t∈B <;> simp [G,ht])
  change ‖∫ x in a..b, F x‖ ≤ _+(∫ x in a..b, G x)
  induction T using Finset.strongInductionOn generalizing a b with
  | _ T ih =>
    by_cases hcut : ∃ c∈T, c∈Ioo a b
    · obtain ⟨c,hcT,hc⟩ := hcut
      let Tl := T.filter (· < c)
      let Tr := T.filter (c < ·)
      have hl : Tl ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun e =>
        (lt_irrefl c) (Finset.mem_filter.mp (show c∈Tl from e.symm ▸ hcT)).2⟩
      have hr : Tr ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun e =>
        (lt_irrefl c) (Finset.mem_filter.mp (show c∈Tr from e.symm ▸ hcT)).2⟩
      have hLeft := ih Tl hl hc.1.le (fun x hx hz => Finset.mem_filter.mpr
        ⟨hT x ⟨hx.1,hx.2.trans hc.2⟩ hz,hx.2⟩)
        (fun x y hx hxy hy => hOsc x y hx hxy (hy.trans hc.2.le))
      have hRight := ih Tr hr hc.2.le (fun x hx hz => Finset.mem_filter.mpr
        ⟨hT x ⟨hc.1.trans hx.1,hx.2⟩ hz,hx.1⟩)
        (fun x y hx hxy hy => hOsc x y (hc.1.le.trans hx) hxy hy)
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
      have hCard : (Tl.card:ℝ)+Tr.card+1 ≤ T.card := by exact_mod_cast
        (show Tl.card+Tr.card+1 ≤ T.card by omega)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable a c) (hF.intervalIntegrable c b),
        ← intervalIntegral.integral_add_adjacent_intervals (hG a c) (hG c b)]
      exact (norm_add_le _ _).trans ((add_le_add hLeft hRight).trans
        (by nlinarith only [mul_le_mul_of_nonneg_right hCard hE]))
    · have hnone (x : ℝ) (hx : x∈Ioo a b) (hz : g x=η ∨ g x= -η) : False :=
        hcut ⟨x,hT x hx hz,hx⟩
      rcases band_no_level hg (fun x hx hz => hnone x hx (Or.inl hz)) with hhi|hhi
      · rcases band_no_level hg (fun x hx hz => hnone x hx (Or.inr hz)) with hlo|hlo
        · have h := hOsc a b le_rfl hab le_rfl (Or.inr hlo)
          exact h.trans (by linarith only [he a b hab,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T.card) hE])
        · have hInt : (∫ x in a..b, G x) = b-a := by
            calc
              _ = ∫ _ in a..b, (1:ℝ) := by
                apply intervalIntegral.integral_congr
                intro x hx
                rw [uIcc_of_le hab] at hx
                exact indicator_of_mem (show x∈B from abs_le.mpr ⟨hlo x hx,hhi x hx⟩) _
              _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
            (C := 1) (f := F) (fun x _ => hFu x)
          rw [abs_of_nonneg (sub_nonneg.mpr hab),one_mul] at h
          exact h.trans (by rw [hInt]; exact le_add_of_nonneg_left (mul_nonneg (by positivity) hE))
      · have h := hOsc a b le_rfl hab le_rfl (Or.inl hhi)
        exact h.trans (by linarith only [he a b hab,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T.card) hE])

end KAM.Supplement
