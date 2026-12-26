import KAM.III.RationalReciprocal
import KAM.III.VariationPieces

noncomputable section
namespace KAM.III
open Set Finset Polynomial MeasureTheory intervalIntegral

theorem rational_polynomial_arctan_integral (T : ℝ[X]) {η a b : ℝ}
    (hη : 0 < η) (hab : a ≤ b) :
    (∫ x in a..b, |T.derivative.eval x| /(η^2+(T.eval x)^2)) ≤
      (T.natDegree+1)*Real.pi/η := by
  classical
  let g := fun x => T.derivative.eval x
  let W := fun x => |g x| /(η^2+(T.eval x)^2)
  let W₀ := fun x => g x/(η^2+(T.eval x)^2)
  let F := fun x => Real.arctan (T.eval x/η)/η
  have hden (x : ℝ) : 0 < η^2+(T.eval x)^2 := by positivity
  have hW : Continuous W := T.derivative.continuous.abs.div
    (continuous_const.add (T.continuous.pow 2)) (fun x => (hden x).ne')
  have hW₀ : Continuous W₀ := T.derivative.continuous.div
    (continuous_const.add (T.continuous.pow 2)) (fun x => (hden x).ne')
  have hF (x : ℝ) : HasDerivAt F (W₀ x) x := by
    have H := (rational_arctan_primitive hη (T.eval x)).comp x (polyEval_hasDerivAt T x)
    change HasDerivAt F ((1/(η^2+(T.eval x)^2))*g x) x at H
    convert H using 1
    unfold W₀
    ring
  have hFt (x y : ℝ) : F y-F x ≤ Real.pi/η := by
    dsimp [F]
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hη.le
    linarith [Real.arctan_lt_pi_div_two (T.eval y/η), Real.neg_pi_div_two_lt_arctan (T.eval x/η)]
  have hmono (u v : ℝ) (huv : u ≤ v)
      (hs : (∀ x ∈ Ioo u v, 0 ≤ g x) ∨ (∀ x ∈ Ioo u v, g x ≤ 0)) :
      (∫ x in u..v, W x) ≤ Real.pi/η := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := u) (b := v) (fun x _ => hF x) (hW₀.intervalIntegrable _ _)
    rcases hs with hs|hs
    · have hh : (∫ x in u..v, W x) = ∫ x in u..v, W₀ x := by
        apply intervalIntegral.integral_congr_Ioo_of_le huv
        intro x hx
        simp only [W,W₀,abs_of_nonneg (hs x hx)]
      rw [hh,hFTC]
      exact hFt u v
    · have hh : (∫ x in u..v, W x) = ∫ x in u..v, -W₀ x := by
        apply intervalIntegral.integral_congr_Ioo_of_le huv
        intro x hx
        simp only [W,W₀,abs_of_nonpos (hs x hx),neg_div]
      rw [hh,intervalIntegral.integral_neg,hFTC,neg_sub]
      exact hFt v u
  have hcuts (S : Finset ℝ) (u v : ℝ) (huv : u ≤ v)
      (hz : ∀ x ∈ Ioo u v, g x=0 → x ∈ S) :
      (∫ x in u..v, W x) ≤ (S.card+1)*Real.pi/η := by
    induction S using Finset.strongInductionOn generalizing u v with
    | _ S ih =>
      by_cases hc : ∃ c ∈ S, c ∈ Ioo u v
      · obtain ⟨c,hc,huc,hcv⟩ := hc
        let Sl := S.filter (· < c)
        let Sr := S.filter (c < ·)
        have hSl : Sl ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨filter_subset _ _,fun he => (lt_irrefl c)
            (mem_filter.mp (show c ∈ Sl from he.symm ▸ hc)).2⟩
        have hSr : Sr ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨filter_subset _ _,fun he => (lt_irrefl c)
            (mem_filter.mp (show c ∈ Sr from he.symm ▸ hc)).2⟩
        have left := ih Sl hSl u c huc.le (fun x hx hxz =>
          mem_filter.mpr ⟨hz x ⟨hx.1,hx.2.trans hcv⟩ hxz,hx.2⟩)
        have right := ih Sr hSr c v hcv.le (fun x hx hxz =>
          mem_filter.mpr ⟨hz x ⟨huc.trans hx.1,hx.2⟩ hxz,hx.1⟩)
        have hdis : Disjoint Sl Sr := disjoint_left.mpr (by
          intro x hl hr
          exact (mem_filter.mp hl).2.not_ge (mem_filter.mp hr).2.le)
        have hsub : Sl ∪ Sr ⊆ S.erase c := by
          intro x hx
          rcases mem_union.mp hx with hx|hx
          · exact mem_erase.mpr ⟨(mem_filter.mp hx).2.ne,(mem_filter.mp hx).1⟩
          · exact mem_erase.mpr ⟨(mem_filter.mp hx).2.ne',(mem_filter.mp hx).1⟩
        have hN := Finset.card_le_card hsub
        rw [card_union_of_disjoint hdis,card_erase_of_mem hc] at hN
        have hpos := card_pos.mpr ⟨c,hc⟩
        have hN' : (Sl.card:ℝ)+Sr.card+1 ≤ S.card := by exact_mod_cast (show Sl.card + Sr.card + 1 ≤ S.card by omega)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hW.intervalIntegrable u c) (hW.intervalIntegrable c v)]
        refine (add_le_add left right).trans ?_
        rw [← add_div,← add_mul]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le) hη.le
      · have hn (x : ℝ) (hx : x ∈ Ioo u v) : g x ≠ 0 := fun h =>
          hc ⟨x,hz x hx h,hx⟩
        have hs : (∀ x ∈ Ioo u v, 0 ≤ g x) ∨ (∀ x ∈ Ioo u v, g x ≤ 0) := by
          by_contra! hh
          obtain ⟨x,hx,hxneg⟩ := hh.1
          obtain ⟨y,hy,hypos⟩ := hh.2
          rcases le_total x y with hxy|hxy
          · obtain ⟨z,hz,hgz⟩ := intermediate_value_Icc hxy T.derivative.continuous.continuousOn
              (show 0 ∈ Icc (g x) (g y) from ⟨hxneg.le,hypos.le⟩)
            exact hn z ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩ hgz
          · obtain ⟨z,hz,hgz⟩ := intermediate_value_Icc' hxy T.derivative.continuous.continuousOn
              (show 0 ∈ Icc (g x) (g y) from ⟨hxneg.le,hypos.le⟩)
            exact hn z ⟨hy.1.trans_le hz.1,hz.2.trans_lt hx.2⟩ hgz
        exact (hmono u v huv hs).trans (by
          have hh : (1:ℝ) ≤ S.card+1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
          simpa only [one_mul] using div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hh Real.pi_pos.le) hη.le)
  change (∫ x in a..b, W x) ≤ _
  by_cases hzero : T.derivative=0
  · have hh := hmono a b hab (.inl (by simp [g,hzero]))
    exact hh.trans (by
      have h₂ : (1:ℝ) ≤ T.natDegree+1 := by linarith [Nat.cast_nonneg (α := ℝ) T.natDegree]
      simpa only [one_mul] using div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₂ Real.pi_pos.le) hη.le)
  · let S := T.derivative.roots.toFinset
    have hS : S.card ≤ T.natDegree :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)))
    have h := hcuts S a b hab (fun x _ hx =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hzero).mpr hx))
    exact h.trans (by gcongr)

end KAM.III