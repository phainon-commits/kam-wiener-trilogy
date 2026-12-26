import KAM.III.PairQuietRationalGroup
import KAM.III.PairQuietLabels
import KAM.III.RationalPairLaw
import KAM.III.RationalSmoothCutoff
import KAM.III.CellBoundary

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II KAM.III.Flow Filter
open Wiener (X)

theorem quiet_labels_eventually :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      RationalLabelLaw (blocks j).P.curr (blocks j).U.curr := by
  have H := tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.3)).comp blocks_P_tendsto) 16
  filter_upwards [H] with j hj hQuiet q hq
  rw [Rat.cast_def]
  exact (blocks j).quiet_small_label_distance hQuiet q.pos q.num hj hq

theorem Realization.quiet_interval_law {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∃ M₀ : ℝ, 512 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ᶠ j in atTop, (blocks j).loud=false →
      let b := blocks j
      let p := (b.P.curr:ℝ)
      ∀ {t L : ℝ} {u v B : Seq}, Cells.SlowSource ω p C u →
      Flow.Physical b.U.curr ω p t B → 0 ≤ L → L ≤ lStar p →
        RationalIntervalLaw u v B p b.U.curr L M rationalCutoff := by
  obtain ⟨K,hK,hχB,_,hχLip⟩ := rationalCutoff_analytic_data
  let M₀ := max 512 (max (Real.exp 1) (max curvatureCost₀ (max curvatureCost₁
    (max (8*rotatedTaylorCost₀) (max (8*rotatedTaylorCost₁)
      (3*fineProductVariationConstant K 0.00001))))))
  refine ⟨M₀,le_max_left _ _,fun M hM₀ => ?_⟩
  have hM : 512 ≤ M := (le_max_left _ _).trans hM₀
  have he : Real.exp 1 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM₀)
  have hM₁ : curvatureCost₀ ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM₀))
  have hM₂ : curvatureCost₁ ≤ M := by dsimp [M₀] at hM₀; exact le_trans (by simp) hM₀
  have hT₁ : rotatedTaylorCost₀ ≤ M/8 := by
    have H : 8*rotatedTaylorCost₀ ≤ M₀ := by dsimp [M₀]; simp
    linarith only [H.trans hM₀]
  have hT₂ : rotatedTaylorCost₁ ≤ M/8 := by
    have H : 8*rotatedTaylorCost₁ ≤ M₀ := by dsimp [M₀]; simp
    linarith only [H.trans hM₀]
  have hK' : 3*fineProductVariationConstant K 0.00001 ≤ M := by
    dsimp [M₀] at hM₀
    exact le_trans (by simp) hM₀
  have hB₁ := tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.0001)).comp blocks_P_tendsto) (128*M^10)
  have hB₂ := tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.25)).comp blocks_P_tendsto) 640
  have hRet := tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.12)).comp blocks_P_tendsto) 64
  filter_upwards [hB₁,hB₂,hRet] with j hB₁ hB₂ hRet hquiet
  dsimp only
  intro t L u v B hu hB hL hL' ν z s w γ n₀ a b d
  obtain ⟨f,heq,hf,hf₁,hsmall,ht₀⟩ := hu
  subst u
  exact quiet_rationalIntervalValue_bound h reg j hquiet hf hf₁ hsmall ht₀ hB hL hL'
    hM he hM₁ hM₂ hT₁ hT₂ hB₁ hB₂ hRet hK hK' rationalCutoff
    (fun _ => rationalCutoff_zero) (fun _ => rationalCutoff_one) hχB hχLip d

end KAM.III.History
