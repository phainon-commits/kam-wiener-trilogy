import KAM.III.PairLoudPowerCalculus

noncomputable section
namespace KAM.III.History.Loud
open Filter

universe u
variable {ι : Type*} {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem ProfilePower.linear {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {w : ℝ}
    (hf : ProfilePower l U f w) (L : F →L[ℝ] G) :
    ProfilePower l U (fun i => L ∘ f i) w := by
  intro n
  obtain ⟨B,hB,h⟩ := hf n
  refine ⟨‖L‖*B,mul_nonneg (norm_nonneg _) hB,h.mono ?_⟩
  intro i hi
  simpa only [mul_assoc] using hi.linear L

theorem ProfilePower.fderivative {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {w : ℝ}
    (hf : ProfilePower l U f w) : ProfilePower l U (fun i => fderiv ℝ (f i)) w := by
  intro n
  obtain ⟨B,hB,h⟩ := hf (n+1)
  exact ⟨B,hB,h.mono (fun _ hi => hi.fderiv_general)⟩

theorem ProfilePower.direction {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {w : ℝ}
    (hf : ProfilePower l U f w) (v : E) : ProfilePower l U (fun i x => fderiv ℝ (f i) x v) w := by
  intro n
  obtain ⟨B,hB,h⟩ := hf (n+1)
  exact ⟨B*‖v‖,mul_nonneg hB (norm_nonneg _),h.mono (fun _ hi => by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hi.direction v)⟩

theorem ProfilePower.translate {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {w : ℝ}
    (hf : ProfilePower l U f w) (v : ι → E) : ProfilePower l U (fun i x => f i (x+v i)) w := by
  intro n
  obtain ⟨B,hB,h⟩ := hf n
  exact ⟨B,hB,h.mono (fun i hi => hi.translate (v i))⟩

theorem ProfilePower.clm_apply {l : Filter ι} {U : ι → ℝ} {f : ι → E → F →L[ℝ] G}
    {g : ι → E → F} {v w : ℝ} (hU : ∀ᶠ i in l, 0 < U i)
    (hf : ProfilePower l U f v) (hg : ProfilePower l U g w) :
    ProfilePower l U (fun i x => f i x (g i x)) (v+w) := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf n
  obtain ⟨B,hB,hb⟩ := hg n
  refine ⟨binomBudget n*A*B,mul_nonneg (mul_nonneg (binomBudget_nonneg n) hA) hB,?_⟩
  filter_upwards [hU,ha,hb] with i hU ha hb
  exact (ha.clm_apply hb).mono (le_of_eq (by rw [Real.rpow_add hU]; ring))

theorem ProfilePower.comp_shift {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {v : ι → E → E}
    {a b : ℝ} (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hv : ProfilePower l U v b) (hb : b ≤ 0) :
    ProfilePower l U (fun i x => f i (x+v i x)) a := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf n
  obtain ⟨B,hB,hb'⟩ := hv n
  let D := 1+B
  have hD : 1 ≤ D := by dsimp [D]; linarith only [hB]
  refine ⟨n.factorial*D^n*A,by positivity,?_⟩
  filter_upwards [ha,hb',hU.eventually (eventually_ge_atTop (1:ℝ))] with i ha hv hi
  have hVr : B*(U i)^b ≤ B := mul_le_of_le_one_right hB (Real.rpow_le_one_of_one_le_of_nonpos hi hb)
  have hV := hv.mono hVr
  exact (ha.comp (contDiff_id.add hV.1) hD (hV.add_id_deriv)).mono (le_of_eq (by ring))

theorem pow_eventual_le_one {l : Filter ι} {U : ι → ℝ} (hU : Tendsto U l atTop)
    {B w : ℝ} (hw : w < 0) :
    ∀ᶠ i in l, B*(U i)^w ≤ 1 := by
  have H := ((tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp hU).const_mul B
  rw [mul_zero] at H
  simpa only [Function.comp_apply,neg_neg] using H.eventually_le_const (show (0:ℝ)<1 by norm_num)

variable [CompleteSpace F]

theorem ProfilePower.variable_shift {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {v : ι → E → E}
    {a b : ℝ} (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hv : ProfilePower l U v b) (hb : b < 0) (w : ι → E) :
    ProfilePower l U (fun i x => f i (x+w i+v i x)-f i (x+w i)) (a+b) := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf (n+1)
  obtain ⟨B,hB,hb'⟩ := hv n
  refine ⟨shiftCost n 1*A*B,mul_nonneg (mul_nonneg (shiftCost_nonneg n zero_le_one) hA) hB,?_⟩
  filter_upwards [ha,hb',pow_eventual_le_one hU (B:=B) hb,hU.eventually (eventually_gt_atTop 0)]
    with i ha hv hi hUi
  exact (ha.profile_shift hv hi zero_le_one (w i)).mono (le_of_eq (by
    unfold shiftCost
    rw [Real.rpow_add hUi]
    ring))

theorem ProfilePower.variable_remainder {l : Filter ι} {U : ι → ℝ}
    {f : ι → E → F} {v : ι → E → E} {a b : ℝ}
    (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hv : ProfilePower l U v b) (hb : b < 0) (w : ι → E) :
    ProfilePower l U (fun i x => f i (x+w i+v i x)-f i (x+w i)-fderiv ℝ (f i) (x+w i) (v i x)) (a+2*b) := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf (n+2)
  obtain ⟨B,hB,hb'⟩ := hv n
  refine ⟨binomBudget n*shiftCost n 1*A*B^2,by positivity [binomBudget_nonneg n,shiftCost_nonneg n zero_le_one],?_⟩
  filter_upwards [ha,hb',pow_eventual_le_one hU (B:=B) hb,hU.eventually (eventually_gt_atTop 0)]
    with i ha hv hi hUi
  exact (ha.profile_remainder hv hi zero_le_one (w i)).mono (le_of_eq (by
    rw [Real.rpow_add hUi,show (2:ℝ)*b=b*2 by ring,Real.rpow_mul hUi.le,Real.rpow_two]
    ring))

end KAM.III.History.Loud
