import KAM.Supplement.RiskTransfer
import KAM.II.PrefixTheorem

/-! Uniform comparison on sequences with bounded, possibly oscillating outer scales. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

variable {p q : ℕ → ℕ} {d : ℕ → ℝ}

theorem transfer_limit {A γ C : ℝ} (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (hq : Tendsto (fun j => (q j:ℝ)) atTop atTop)
    (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r)
    (hd : ∃ R : ℝ, ∀ᶠ j in atTop, d j ≤ R)
    (hu : ∀ᶠ j in atTop, upperWindow ω (p j) (q j) A)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, rowCap ω (p j) (q j) (max W (d j)+ε)) :
    transferLaw ω p q d := by
  obtain ⟨D,hd⟩ := hd
  intro z hz ε he
  let R := max 12 (max z D+ε/2)
  have hε : 0 < min 1 (ε/2) := by positivity
  filter_upwards [hp.eventually_gt_atTop 0,hq.eventually_gt_atTop 0,hd,hu,hl (ε/2) (by positivity),
    (radius_zero hp).eventually (eventually_le_nhds (Shell.small_pos 2 h.positive r)),
    (column_loss_zero hp A R).eventually (eventually_le_nhds hε),
    (clip_cost_zero hp hq (R+1)).eventually (eventually_le_nhds (show 0 < ε/4 by positivity))]
    with j hp' hq' hD hu' hL ht hA hC
  intro ok ho hc
  exact transfer_one (Nat.cast_pos.mp hp') (Nat.cast_pos.mp hq') a h ht hu' hz he
    (le_max_left _ _) ((add_le_add_left (max_le_max (le_refl z) hD) _).trans
      (le_max_right _ _)) hL hA hC ho hc

theorem transfer_sparse {hw : Irrational ω} (sp : SparsePairs hw) (hc : CentralThin sp) :
    transferLaw ω sp.P sp.Q (fun _ => 0) := by
  obtain ⟨C,_,_,hreg⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1) r
  have reg := hreg sp.data
  obtain ⟨A,ha,hwin⟩ := physical_window sp reg hc
  have hq : Tendsto (fun j => (sp.Q j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.cast_le.mpr (den_mono hw (Nat.le_succ _))) (Flow.p_top sp)
  intro z hz ε hε
  refine transfer_limit (A:=A) (d:=fun _ => 0) (Flow.p_top sp) hq sp.data reg
    ⟨0,Eventually.of_forall fun _ => le_rfl⟩
    (hwin.mono fun j h => physical_upper_window sp reg j ha h) ?_ hz hε
  intro η hη
  simpa only [max_eq_left ((by norm_num : (0:ℝ) ≤ 6.85).trans peak_lower)] using rows_sparse sp hη

end KAM.Supplement
