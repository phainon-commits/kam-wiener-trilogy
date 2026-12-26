import KAM.II.ContinuityFinite

/-! Ordinary continuity persists at the endpoint without any kernel decay. -/
noncomputable section
namespace KAM.II
open KAM.I Shell Filter Topology
open Wiener (X proj)
variable {ω τ γ C r s T : ℝ}

theorem actual_continuousOn (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (hs : T ≤ small τ C r) :
    ContinuousOn (actual ω r s) (Metric.closedBall 0 T) := by
  intro f hf
  have hp := a.pos
  let M := shellCost r s * (γ⁻¹)^2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl : Tendsto (fun n => M * (‖f‖ - ‖Fit.pref (n+1) f‖)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (((Fit.pref_limit f).norm.const_sub ‖f‖).const_mul M)
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  let L := Fit.size n
  have hL : 0 < L := by unfold L Fit.size;positivity
  obtain ⟨B,hB,hh⟩ := finite_lip a h hL
  let tail : X → ℝ := fun g => M * (‖g‖ - ‖proj L g‖)
  have ht : tail f < ε/3 := hn
  have ht' : Continuous tail :=
    continuous_const.mul (continuous_norm.sub (proj L).continuous.norm)
  have hg' : Continuous (fun g => B * ‖proj L g - proj L f‖) :=
    continuous_const.mul (((proj L).continuous.sub continuous_const).norm)
  have hi : B * ‖proj L f - proj L f‖ < ε/3 := by simp;positivity
  have hb (x : X) (hx : ‖x‖ ≤ small τ C r) :
      dist (actual ω r s x) (actual ω r s (proj L x)) ≤ tail x := by
    rw [dist_eq_norm]
    exact actual_tail a h (small_pos τ h.positive r) le_rfl hx (by positivity)
      zero_lt_one a.major (n+1) (by rw [one_mul];exact level_ge _)
  filter_upwards [self_mem_nhdsWithin,(ht'.continuousWithinAt (x := f)).eventually
    (gt_mem_nhds ht),(hg'.continuousWithinAt (x := f)).eventually (gt_mem_nhds hi)] with g hg ht₀ hi₀
  have hf' : ‖f‖ ≤ small τ C r := le_trans (by simpa using hf) hs
  have hg₀ : ‖g‖ ≤ small τ C r := le_trans (by simpa using hg) hs
  have hd : dist (actual ω r s (proj L g)) (actual ω r s (proj L f)) < ε/3 := by
    rw [dist_eq_norm]
    exact (hh g f hg₀ hf').trans_lt hi₀
  have hv : dist (actual ω r s g) (actual ω r s (proj L g)) < ε/3 :=
    (hb g hg₀).trans_lt ht₀
  have hw := (hb f hf').trans_lt ht
  rw [dist_comm] at hw
  refine (dist_triangle _ (actual ω r s (proj L g)) _).trans_lt ?_
  linarith [dist_triangle (actual ω r s (proj L g)) (actual ω r s (proj L f)) (actual ω r s f)]

end KAM.II
