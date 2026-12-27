import KAM.Supplement.RiskMax
import KAM.Supplement.VarBounds

/-! The unrestricted constant also bounds each carrier with a restricted observation. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

theorem caps.mono {p q : ℕ → ℕ} {ok ok' : ℕ → X → Prop} {z : ℝ}
    (hc : caps ω p q ok z) (hi : ∀ᶠ j in atTop, ∀ G, ok' j G → ok j G) :
    caps ω p q ok' z := by
  intro ε hε
  filter_upwards [hc ε hε,hi] with j hj hk
  exact hj.filter hk

theorem caps_all {p q : ℕ → ℕ} {γ C : ℝ}
    (hp : Tendsto (fun j => (p j:ℝ)) atTop atTop)
    (a : Assumptions ω 2 γ r 0) (h : Shell.Regime ω 2 γ C r) (ok : ℕ → X → Prop) :
    caps ω p q ok Profile.K := by
  intro ε hε
  filter_upwards [hp.eventually_gt_atTop 0,(radius_zero hp).eventually
    (eventually_le_nhds (Shell.small_pos 2 h.positive r))] with j hp' ht
  intro G hg _ _ L _ _
  have hu := (History.Loud.full_axis a h (hg.trans ht)).mem
  have hr : RealSeq (axis ω r 0 G) := (Jet.unpack_real _ _).2
  refine le_trans ?_ (le_add_of_nonneg_right hε.le)
  exact (band_sample_summable hu hr (p j) (q j) L).tsum_le_of_sum_le
    (Sharp.carrier_K hu hr le_rfl (Nat.cast_pos.mp hp') L (q j))

theorem caps_all_sparse {hw : Irrational ω} (sp : SparsePairs hw) (ok : ℕ → X → Prop) :
    caps ω sp.P sp.Q ok Profile.K := by
  obtain ⟨_,_,_,hr⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1) r
  exact caps_all (Flow.p_top sp) sp.data (hr sp.data) ok

end KAM.Supplement
