import KAM.Supplement.BroadDecay
import KAM.Supplement.RiskLaw
import KAM.Supplement.DelayedLinear

/-! Uniform comparison with the larger of the sample bound and the delayed linear row. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

open KAM.III.Profile

def upperWindowR (ω η H : ℝ) (P Q : ℕ) (A : ℝ) : Prop :=
  ∀ {R x : ℝ} {ok : X → Prop}, 3 ≤ x → x ≤ R → rowCap ω P Q x →
  rawCap ω P Q ok x → coverage ω P Q ok (x+columnLossR η H P A R)

theorem physical_upper_windowR {hw : Irrational ω} {A C : ℝ} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) (ha : 0 ≤ A)
    (hw' : ColumnWindowR ω h.H (h.P j) (h.Q j) C A) :
    upperWindowR ω h.γ h.H (h.P j) (h.Q j) A := by
  intro R x ok hx hr hl hc
  have hp : 0 < h.P j := ReadyPairs.den_pos hw _
  have hq : 0 < h.Q j := ReadyPairs.den_pos hw _
  have hx' : 0 ≤ x := le_trans (by norm_num) hx
  have hR := hx'.trans hr
  have hne : 0 ≤ columnLossR h.γ h.H (h.P j) A R :=
    (show 0 ≤ Sharp.lowCostR h.γ A*R*(0+Sharp.error (h.P j)) from
        mul_nonneg (mul_nonneg (Sharp.lowCostR_pos h.γ ha).le hR)
          (add_nonneg le_rfl (Sharp.error_pos hp).le)).trans
      (column_loss_leR h.γ h.H h.H_ge hp ha hR le_rfl
        (mul_nonneg (sq_nonneg _) (rad_pos hp).le)).1
  exact coverage_of_columns h.data reg hp hq hw'.small (add_nonneg hx' hne)
    (physical_columnsR h reg j ha hw' hx hr hl hc)

theorem transfer_oneR {A H R γ C z d ε : ℝ}
    (hp : 0 < P) (hq : 0 < Q)
    (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r)
    (ht : rad P ≤ Shell.small 2 C r) (hu : upperWindowR ω γ H P Q A)
    (hz : W ≤ z) (he : 0 < ε) (hR : 12 ≤ R)
    (hr : max z d+ε/2 ≤ R) (hl : rowCap ω P Q (max W d+ε/2))
    (hloss : columnLossR γ H P A R ≤ min 1 (ε/2))
    (hclip : clipCost P Q (R+1) ≤ ε/4) {ok : X → Prop} (ho : ok 0)
    (hc : sampleCap ω P Q ok (z+ε/4)) :
    errorsAtMost ω P Q ok (max z d+ε) := by
  have hZ : max W d+ε/2 ≤ max z d+ε/2 := add_le_add_left (max_le_max hz le_rfl) _
  have hZ' : 3 ≤ max z d+ε/2 := by linarith [peak_lower,le_max_left z d]
  have hcoarse := hu (by linarith : 3 ≤ R) le_rfl (hl.mono (hZ.trans hr))
    (rawCap.all a h ht hR)
  have hc' : coverage ω P Q (fun _ => True) (R+1) := by
    intro f hf _
    exact (hcoarse f hf trivial).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (hloss.trans (min_le_left _ _)) _) (scale_pos hp hq).le)
  have hraw := hc.to_raw a h ht hc'
  have hz' : z+ε/4+clipCost P Q (R+1) ≤ max z d+ε/2 := by
    linarith only [hclip,le_max_left z d]
  have hfinal := hu hZ' hr (hl.mono hZ) (hraw.mono hz')
  have hy : max z d+ε/2+columnLossR γ H P A R ≤ max z d+ε := by
    linarith only [hloss.trans (min_le_right _ _)]
  have hb := hfinal.risks hp hq ho
  exact ⟨hb.1.trans hy,hb.2.trans hy⟩

variable {p q : ℕ → ℕ} {d : ℕ → ℝ}

theorem transfer_limitR {A H γ C : ℝ} (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hq : Tendsto (fun j => (q j:ℝ)) atTop atTop)
    (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r)
    (hd : ∃ R : ℝ, ∀ᶠ j in atTop, d j ≤ R)
    (hu : ∀ᶠ j in atTop, upperWindowR ω γ H (p j) (q j) A)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, rowCap ω (p j) (q j) (max W (d j)+ε)) :
    transferLaw ω p q d := by
  obtain ⟨D,hd⟩ := hd
  intro z hz ε he
  let R := max 12 (max z D+ε/2)
  have hε : 0 < min 1 (ε/2) := by positivity
  filter_upwards [hp.eventually_gt_atTop 0,hq.eventually_gt_atTop 0,hd,hu,hl (ε/2) (by positivity),
    (radius_zero hp).eventually (eventually_le_nhds (Shell.small_pos 2 h.positive r)),
    (column_loss_zeroR γ H hp A R).eventually (eventually_le_nhds hε),
    (clip_cost_zero hp hq (R+1)).eventually (eventually_le_nhds (show 0 < ε/4 by positivity))]
    with j hp' hq' hD hu' hL ht hA hC
  intro ok ho hc
  exact transfer_oneR (Nat.cast_pos.mp hp') (Nat.cast_pos.mp hq') a h ht hu' hz he
    (le_max_left _ _) ((add_le_add_left (max_le_max (le_refl z) hD) _).trans
      (le_max_right _ _)) hL hA hC ho hc

theorem transfer_ready {hw : Irrational ω} (sp : ReadyPairs hw) (hc : CentralThinR sp) :
    transferLaw ω sp.P sp.Q (fun j => shiftDelayScore (sp.Q j) (sp.U (j+1))) := by
  obtain ⟨C,_,_,hreg⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) sp.γ_pos r
  have reg := hreg sp.data
  obtain ⟨A,ha,hwin⟩ := physical_windowR sp reg hc
  intro z hz ε hε
  exact transfer_limitR (A := A) (H := sp.H) sp.p_top sp.q_top sp.data reg
    ⟨sp.H,Eventually.of_forall sp.delay_score_le⟩
    (hwin.mono fun j h => physical_upper_windowR sp reg j ha h)
    (fun _ he => sp.delayed_row_cap_eventually he) hz hε

end KAM.Supplement
