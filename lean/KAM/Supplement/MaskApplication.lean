import KAM.Supplement.JumpBoundary
import KAM.Supplement.VarNumericWeights
import KAM.Supplement.MaskRotation

/-! An actual fixed rotation for which the later jump masks every sparse leading gain. -/
noncomputable section
namespace KAM.Supplement

open KAM.I KAM.II KAM.III KAM.III.Profile Filter Topology

/-- The lower delay bound leaves a positive margin even at the full optimum. -/
theorem mask_margin : K + 1 < (16:ℝ)^(101/100:ℝ) := by
  have hK : K ≤ mass := by
    apply le_of_tendsto Zsharp_tendsto_K
    filter_upwards with s
    obtain ⟨b,p,_,hp⟩ := Zsharp_attained s
    exact hp ▸ B_le_mass b p
  have hl : (16:ℝ) ≤ (16:ℝ)^(101/100:ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16)
        (by norm_num : (1:ℝ) ≤ 101/100)
  linarith only [hK, mass_lt_1137, hl]

private theorem mask_risk {ω : ℝ} {p q : ℕ → ℕ} {ok : ℕ → Wiener.X → Prop}
    {a : ℕ → ℝ} {x : ℝ} (h : ∀ᶠ j in atTop, x ≤ a j)
    (ht : asymptoticRisk ω p q ok (fun j => max x (a j))) :
    asymptoticRisk ω p q ok a := by
  constructor
  · apply ht.1.congr'
    filter_upwards [h] with j hj
    exact congrArg (riskJ ω (p j) (q j) (ok j) - ·) (max_eq_right hj)
  · apply ht.2.congr'
    filter_upwards [h] with j hj
    exact congrArg (riskB ω (p j) (q j) (ok j) - ·) (max_eq_right hj)

/-- On a single rotation the delayed term dominates even the unrestricted constant.
Every target through K is attained at budget zero, simultaneously for all bandwidths.
The sparse phase optima themselves are still strictly increasing. -/
theorem masked_rotation_exists :
    ∃ ω : ℝ, ∃ hw : Irrational ω, ∃ h : WidePairs hw,
      (∀ j : ℕ, (16:ℝ)^(101/100:ℝ) < h.delayRatio j ∧
        h.delayRatio j ≤ (32:ℝ)^(101/100:ℝ)) ∧
      (∀ᶠ j in atTop, ∀ z : ℝ, z ≤ K → ∀ (m : ℕ) (l : Loss) (b : CountRange),
        nu l b ω (h.P j) (h.Q j) m z = 0) ∧
      asymptoticRisk ω h.P h.Q (fun _ _ => True) h.delayRatio ∧
      (∀ s : ℕ, asymptoticRisk ω h.P h.Q (fun _ => Sparse s) h.delayRatio ∧
        asymptoticRisk ω h.P h.Q (fun j => few (h.P j) s) h.delayRatio) ∧
      StrictMono Zsharp := by
  obtain ⟨ω,hw,h,hs⟩ := Mask.mask_rotation_first_hit
  have hb (j : ℕ) : (16:ℝ)^(101/100:ℝ) < h.delayRatio j ∧
      h.delayRatio j ≤ (32:ℝ)^(101/100:ℝ) := by
    have hj := hs j
    have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
    have hu : 0 < (h.U (j+1):ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
    exact ⟨mask_delay_lower hq hu hj.2.2.1,
      (div_le_iff₀ (Real.rpow_pos_of_pos hq (2-r))).2 (mask_delay_upper hq hj.2.1)⟩
  have hδ : ∀ᶠ j in atTop, K+1 ≤ h.delayRatio j :=
    Eventually.of_forall fun j => (mask_margin.trans (hb j).1).le
  have hk : ∀ᶠ j in atTop, K ≤ h.delayRatio j :=
    hδ.mono fun _ hj => (le_add_of_nonneg_right zero_le_one).trans hj
  refine ⟨ω,hw,h,hb,?_,mask_risk hk (theorem_full h).2,?_,Zsharp_strictMono⟩
  · filter_upwards [zero_budget_from_delay h zero_lt_one hδ] with j hj
    intro z hz m l b
    have he : countMin (countedError l b ω (h.P j) (h.Q j) m) K =
        ((0:ℕ) : WithTop ℕ) := hj m l b
    change countMin (countedError l b ω (h.P j) (h.Q j) m) z = ((0:ℕ) : WithTop ℕ)
    exact countMin_spec.mpr ⟨hz.trans (countMin_spec.mp he).1,
      fun k hk' => (Nat.not_lt_zero k hk').elim⟩
  · intro s
    have hle := hk.mono fun _ hj => (Zsharp_le_K s).trans hj
    have hf := theorem_few h s
    exact ⟨mask_risk hle hf.1,mask_risk hle hf.2.1⟩

end KAM.Supplement
