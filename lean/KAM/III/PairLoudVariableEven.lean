import KAM.III.PairLoudPowerDifferences

noncomputable section
namespace KAM.III.History.Loud
open Filter

universe u
variable {ι : Type*} {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Difference between variable-shift and fixed-shift second differences. The first
derivative is multiplied by the sum of the two edge displacements. -/
theorem ProfilePower.variable_even {l : Filter ι} {U : ι → ℝ} {f : ι → E → F}
    {p m : ι → E → E} {w : ι → E} {a b c d e : ℝ}
    (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hp : ProfilePower l U p b) (hm : ProfilePower l U m b)
    (hs : ProfilePower l U (fun i => p i+m i) c)
    (hw : ScalarPower l U (fun i => ‖w i‖) d)
    (hb : b < 0) (hd : d < 0) (he : max c (max (b+d) (2*b)) ≤ e) :
    ProfilePower l U (fun i x =>
      (f i (x+w i+p i x)-f i (x+w i))+(f i (x-w i+m i x)-f i (x-w i))) (a+e) := by
  have hpos := hU.eventually (eventually_gt_atTop (0:ℝ))
  have hbig := hU.eventually (eventually_ge_atTop (1:ℝ))
  have hW₁ : c ≤ e := (le_max_left _ _).trans he
  have hW₂ : b+d ≤ e := (le_max_left _ _).trans ((le_max_right _ _).trans he)
  have hW₃ : 2*b ≤ e := (le_max_right _ _).trans ((le_max_right _ _).trans he)
  have hrp := (hf.variable_remainder hU hp hb w).weaken hbig (show a+2*b ≤ a+e by linarith only [hW₃])
  have hrm := (hf.variable_remainder hU hm hb (fun i => -w i)).weaken hbig (show a+2*b ≤ a+e by linarith only [hW₃])
  have hw' : ScalarPower l U (fun i => ‖-w i‖) d := by simpa only [norm_neg] using hw
  have hlp := ((hf.fderivative.fixed_step hU hw hd).clm_apply hpos hp).weaken hbig
    (show a+d+b ≤ a+e by linarith only [hW₂])
  have hlm := ((hf.fderivative.fixed_step hU hw' hd).clm_apply hpos hm).weaken hbig
    (show a+d+b ≤ a+e by linarith only [hW₂])
  have hls := (hf.fderivative.clm_apply hpos hs).weaken hbig (show a+c ≤ a+e by linarith only [hW₁])
  have H := (((hrp.add hrm).add hlp).add hlm).add hls
  convert H using 1
  funext i x
  simp only [Pi.add_apply,profileStep,sub_eq_add_neg,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply,map_add]
  abel

end KAM.III.History.Loud
