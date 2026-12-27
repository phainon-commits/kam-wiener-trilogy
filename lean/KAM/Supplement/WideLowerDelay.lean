import KAM.Supplement.DelayedLinear
import KAM.Supplement.RiskMax

/-! General bounded-delay tests and the lower comparison for the original real force ball. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile Filter
open Wiener (X proj)
open scoped Topology

theorem wide_delay_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    {C : ℝ} (reg : Shell.Regime ω 2 h.γ C r) (ok : ℕ → X → Prop) (hOk : ∀ j, ok j 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (ok j) (shiftDelayScore (h.Q j) (h.U (j+1))-ε) := by
  have hPQ (j : ℕ) : h.P j ≤ h.Q j := den_mono hw (Nat.le_succ _)
  have hQU (j : ℕ) : h.Q j ≤ h.U (j+1) := den_mono hw (h.separated j)
  have hU : Tendsto (fun j => (h.U (j+1):ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.cast_le.mpr ((hPQ j).trans (hQU j))) h.p_top
  have hjump : ∀ᶠ j in atTop, 0 < h.P j ∧ 0 < h.Q j ∧ 1 ≤ h.index (j+1) ∧
      cut (h.P j) < h.U (j+1) ∧ (h.U (j+1):ℝ)^2 ≤ (CF.den hw (h.index (j+1)+1):ℝ) ∧ ok j 0 := by
    filter_upwards [h.crossover_bracket] with j hj
    have hp : 0 < h.P j := ReadyPairs.den_pos hw _
    have hk : 0 < crossoverK (h.P j) := hp.trans_le hj.1
    refine ⟨hp,ReadyPairs.den_pos hw _,(Nat.le_add_right _ _).trans (h.index_ge (j+1)),
      (Nat.sub_lt hk (by decide)).trans_le (hj.2.trans (hQU j)),?_,hOk j⟩
    exact_mod_cast (h.P_bounds (j+1)).1
  have hd : ∀ᶠ j in atTop, shiftDelayScore (h.Q j) (h.U (j+1)) ≤ h.H :=
    Eventually.of_forall h.delay_score_le
  exact shift_bounded_delay_pairGap_eventually h.data reg h.P h.Q (fun j => h.index (j+1)) ok
    h.p_top hU hjump (zero_le_one.trans h.H_ge) hd hε

theorem delayTestsR {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    delayTests ω h.P h.Q (fun j => shiftDelayScore (h.Q j) (h.U (j+1))) := by
  obtain ⟨C,_,_,hreg⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) h.γ_pos r
  intro ε hε
  filter_upwards [wide_delay_pairGap_eventually h (hreg h.data)
    (fun _ G => G=0) (fun _ => rfl) hε] with j hj
  intro _ b hb
  exact hj.mono (fun G hG => hG.symm ▸ hb)

theorem lower_lawR {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    lowerLaw ω h.P h.Q := by
  obtain ⟨C,_,_,hreg⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) h.γ_pos r
  exact lower_law_of_regime h.p_top h.q_top h.data (hreg h.data)

end KAM.Supplement
