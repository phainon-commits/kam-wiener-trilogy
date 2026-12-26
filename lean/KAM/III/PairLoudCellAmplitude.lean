import KAM.III.PairLoudErrorProfiles

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Set KAM.II.Packet
namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

def cellCut (t : ℝ) : ℝ := interior 0.25 0.29 0.66 0.70 t

theorem cellCut_one {t : ℝ} (ht : t ∈ Icc (0.29:ℝ) 0.66) : cellCut t=1 :=
  interior_one (by norm_num) (by norm_num) ht

theorem cellCut_zero {t : ℝ} (ht : t ≤ 0.25 ∨ 0.70 ≤ t) : cellCut t=0 :=
  interior_zero (by norm_num) (by norm_num) ht

def cellMix (c : CellIndex hw A) (t : ℝ) :=
  mask (c.localOuterMask 0 t)-waveR (c.innerWavePhase t)*mask (c.localOuterMask 1 t)

def cellAmp (c : CellIndex hw A) (y : ℝ) : ℂ :=
  let t := y-c.xShift
  cellCut t • (waveR (c.phaseError t)*c.cellMix t)

theorem cellCut_power : Jets (fun (_ : CellIndex hw A) => cellCut) 0 := by
  intro n
  obtain ⟨B,hB,h⟩ := compact_scalar_budget (a:=0.25) (b:=0.70) (interior_contDiff ..)
    (fun _ h => cellCut_zero h)
  exact ⟨B,zero_le_one.trans hB,Eventually.of_forall fun _ => by
    rw [Real.rpow_zero,mul_one]
    exact h⟩

theorem cellAmp_power (h : Realization hw) (hA : 1 ≤ A) : Jets (cellAmp : CellIndex hw A → ℝ → ℂ) 0 := by
  have hO (l : ℝ) : Jets (fun c : CellIndex hw A => c.localOuterMask l) 0 :=
    by
      apply (mOuter_power.along_small_path large (localW_offset_power h hA l) le_rfl initialAngles).eq_of_fun
      exact Eventually.of_forall fun c t => by simp only [localOuterMask,localW,localAngles,add_assoc]
  have hI := ((innerWave_error_power h hA).weaken large
    (show fD.height+1 ≤ 0 by norm_num [fD,a,l₀,alpha,mu,dExponent])).add (leadingInner_power hA)
  have hI' : Jets (innerWavePhase : CellIndex hw A → ℝ → ℝ) 0 := by
    apply hI.eq_of_fun
    exact Eventually.of_forall fun _ _ => sub_add_cancel _ _
  have hM := ((hO 0).comp_fixed_scalar large le_rfl mask_smooth).sub
    (((hI'.comp_fixed_scalar large le_rfl waveR_smooth).cmul pos
      ((hO 1).comp_fixed_scalar large le_rfl mask_smooth)).weaken large (by norm_num))
  have hE := (phaseError_power h hA).comp_fixed_scalar large (by norm_num [saving]) waveR_smooth
  have H := (cellCut_power.smul pos (hE.cmul pos hM)).translate (fun c => -c.xShift)
  simp only [add_zero] at H
  apply H.eq_of_fun
  refine Eventually.of_forall fun c t => ?_
  exact congrArg (fun x => cellCut x • (waveR (c.phaseError x)*c.cellMix x))
    (sub_eq_add_neg t c.xShift).symm

theorem cellAmp_support {c : CellIndex hw A} {y : ℝ} (h : c.cellAmp y ≠ 0) :
    y-c.xShift ∈ Ioo (0.25:ℝ) 0.70 := by
  have hh : cellCut (y-c.xShift) ≠ 0 := by intro hh; exact h (by simp [cellAmp,hh])
  exact ⟨lt_of_not_ge (fun H => hh (cellCut_zero (.inl H))),
    lt_of_not_ge (fun H => hh (cellCut_zero (.inr H)))⟩

theorem cellAmp_relative_support {c : CellIndex hw A} {y : ℝ} (h : c.cellAmp y ≠ 0) :
    y ∈ Ioc c.xShift (1+c.xShift) := by
  have hh := cellAmp_support h
  exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

theorem cellAmp_common_support {c : CellIndex hw A} {y : ℝ}
    (hc : |c.xShift| ≤ 0.01) (h : c.cellAmp y ≠ 0) :
    y ∈ Icc (0:ℝ) 1 := by
  have hh := cellAmp_support h
  have hhc := abs_le.mp hc
  exact ⟨by linarith only [hh.1,hhc.1],by linarith only [hh.2,hhc.2]⟩

theorem plateau_compare (h : Realization hw) (hA : 1 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : CellIndex hw A in lfilter hw A, ∀ y ∈ Icc (0.43:ℝ) 0.52,
      ‖c.cellAmp y-mask (c.leadingOuter (y-c.xShift))*mask (c.leadingInner (y-c.xShift))‖ ≤ ε := by
  have hSlope : 0 < unitSlope := zero_lt_one.trans_le Positive.unitSlope_one
  let q := ε/(8*unitSlope)
  have hq : 0 < q := by dsimp [q]; positivity
  filter_upwards [(xShift_power (hw:=hw) hA).eventually_small grow
      (sub_neg.mpr parameter_margins.2.1) (by norm_num : 0 < (0.01:ℝ)),
    (phaseError_power h hA).value_small grow (by norm_num [saving]) hq,
    (outer_mask_error_power h hA 0).value_small grow (by norm_num) hq,
    (outer_mask_error_power h hA 1).value_small grow (by norm_num) hq,
    (innerWave_error_power h hA).value_small grow (by norm_num [fD,a,l₀,alpha,mu,dExponent]) hq]
    with c hc he ha hb ht
  intro y hy
  let s := y-c.xShift
  have hCut : cellCut s=1 := cellCut_one
    ⟨by dsimp [s]; linarith only [hy.1,(abs_le.mp hc).2],
      by dsimp [s]; linarith only [hy.2,(abs_le.mp hc).1]⟩
  have H := mask_factor_perturbation (c.phaseError s) (c.localOuterMask 0 s) (c.localOuterMask 1 s)
    (c.innerWavePhase s) (c.leadingOuter s) (c.leadingInner s)
  change ‖cellCut s • (waveR (c.phaseError s)*c.cellMix s)-_‖ ≤ _
  rw [hCut,one_smul]
  exact H.trans ((mul_le_mul_of_nonneg_left (show 4*|c.phaseError s|+|c.localOuterMask 0 s-c.leadingOuter s|+
      |c.localOuterMask 1 s-c.leadingOuter s|+2*|c.innerWavePhase s-c.leadingInner s| ≤ 8*q by
    simp only [Real.norm_eq_abs] at he ha hb ht
    linarith only [he s,ha s,hb s,ht s]) hSlope.le).trans_eq (by dsimp [q]; field_simp))

end CellIndex
end KAM.III.History.LoudPhase
