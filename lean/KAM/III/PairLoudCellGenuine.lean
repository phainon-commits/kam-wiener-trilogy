import KAM.III.PairLoudCellAmplitude
import KAM.III.PairLoudCombinedPull

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter Set KAM.II.Packet

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

structure CellSmall (i : ProfileIndex hw A) : Prop where
  fast : ∀ x, |i.fast x| ≤ 0.005
  shift : ∀ x, |i.innerDisplacement 0 x| * i.u ≤ 0.001 ∧ |i.innerDisplacement 1 x| * i.u ≤ 0.001
  D : (i.p.cells.D:ℝ)/i.u ≤ 0.001
  BD : |(i.p.cells.B:ℝ)/i.p.cells.D| ≤ 0.002
  m : (200:ℝ) ≤ i.p.cells.m
  wide : 40*(i.p.cells.m:ℝ) ≤ i.u/i.p.cells.D
  largeD : (100:ℝ) ≤ i.p.cells.D

theorem cellSmall_eventually (h : Realization hw) (hA : 1 ≤ A) :
    ∀ᶠ i : ProfileIndex hw A in scales hw A, CellSmall i := by
  have hf := (fastJets (hw:=hw) hA).1.value_small grow (by norm_num) (by norm_num : (0:ℝ)<0.005)
  have hsmall (l : ℝ) := ((inner_profile_power h hA l).const_smul pos U_pow).value_small grow
    (by norm_num) (by norm_num : (0:ℝ)<0.001)
  have hD := (((D_power (hw:=hw) (A:=A)).mul pos inv_U_pow).eventually_small grow
    (by norm_num [dExponent]) (by norm_num : (0:ℝ)<0.001))
  have hBD := (βB_power (hw:=hw) (A:=A)).eventually_small grow
    (by norm_num [dExponent,Loud.p]) (by norm_num : (0:ℝ)<0.002)
  have hM := ((tendsto_rpow_atTop (by norm_num [mu] : 0<mu)).comp (grow (hw:=hw) (A:=A))).const_mul_atTop
    (show 0 < (6:ℝ)^(-mu) by positivity)
  have hD₁ := ((tendsto_rpow_atTop (by norm_num [dExponent] : 0<dExponent)).comp (grow (hw:=hw) (A:=A))).const_mul_atTop
    (show 0 < (6:ℝ)^(-dExponent) by positivity)
  have hWide := (((D_power (hw:=hw) (A:=A)).mul pos (m_power (hw:=hw) (A:=A))).mul pos inv_U_pow).eventually_small grow
    (by norm_num [dExponent,mu]) (by norm_num : (0:ℝ)<1/40)
  filter_upwards [hf,hsmall 0,hsmall 1,hD,hBD,hM.eventually (eventually_ge_atTop (200:ℝ)),
    hD₁.eventually (eventually_ge_atTop (100:ℝ)),hWide,pos (hw:=hw) (A:=A)]
    with i hf h₀ h₁ hD hBD hM hD₁ hWide hp
  have hm := (Loud.Block.loud_m_bounds (blocks i.j) i.loud).1
  have hd := ((blocks i.j).loud_D_scale i.loud).1
  have hpD : 0 < (i.p.cells.D:ℝ) := by exact_mod_cast i.p.cells.Dpos
  refine ⟨by simpa only [Real.norm_eq_abs] using hf,?_,?_,hBD,?_,?_,?_⟩
  · intro x
    have h (l : ℝ) (H : ‖i.u • i.innerDisplacement l x‖ ≤ 0.001) : |i.innerDisplacement l x| * i.u ≤ 0.001 := by
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_comm] using H
    exact ⟨h 0 (h₀ x),h 1 (h₁ x)⟩
  · rw [div_eq_mul_inv]
    exact (le_abs_self _).trans hD
  · rw [i.lift.center]
    exact hM.trans hm
  · have hh := (le_abs_self _).trans hWide
    change (i.p.cells.D:ℝ)*(i.p.cells.m:ℝ)*i.u⁻¹ ≤ _ at hh
    rw [le_div_iff₀ hpD]
    rw [← div_eq_mul_inv,div_le_iff₀ hp] at hh
    linarith only [hh]
  · rw [i.lift.center]
    exact hD₁.trans (by
      change (6:ℝ)^(-dExponent)*i.u^dExponent ≤ _
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 6),mul_comm,← div_eq_mul_inv]
      exact hd)

end ProfileIndex

namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

def physicalSample (c : CellIndex hw A) (t : ℝ) := ((c.n:ℝ)+t)/c.u
def physicalFast (c : CellIndex hw A) (t : ℝ) := c.p.fastLift smoothShapes (c.physicalSample t)
def physicalQ (c : CellIndex hw A) (z : ℝ) := 1+c.index.qFast ((c.p.cells.U:ℝ)*z)
def physicalW (c : CellIndex hw A) (l t : ℝ) := c.p.inner smoothShapes c.physicalQ l (c.physicalFast t)

theorem u_align (c : CellIndex hw A) : (c.p.cells.U:ℝ)=c.u := by rw [c.index.lift.center]; rfl

theorem physicalFast_scaled (c : CellIndex hw A) (t : ℝ) :
    c.u*c.physicalFast t=(c.n:ℝ)+t+c.index.fast t := by
  have hU : c.p.tune.U=c.u := c.p.alignU.trans c.u_align
  have hp : c.u≠0 := hU ▸ c.p.tune.Upos.ne'
  simp only [physicalFast,c.p.fastLift_chart,c.u_align,hU,physicalSample,mul_div_cancel₀ _ hp]
  have hf (x : ℝ) : fastChart c.p.tune.ratio c.p.tune.b c.u x=c.index.fast x := by
    rw [← hU]
  rw [hf]
  have h := (fastChart_periodic c.p.tune.ratio c.p.tune.b c.p.tune.U).int_mul c.n t
  simp only [mul_one] at h
  change c.index.fast (t+(c.n:ℝ))=c.index.fast t at h
  rw [add_comm t (c.n:ℝ)] at h
  rw [h]

theorem physicalFast_cell (c : CellIndex hw A) {t : ℝ} (ht : t ∈ Icc (0.2:ℝ) 0.75) :
    c.physicalFast t=c.p.cells.cellLift c.n (c.localV t) := by
  have hU : c.p.tune.U=c.u := c.p.alignU.trans c.u_align
  have hu : c.u≠0 := hU ▸ c.p.tune.Upos.ne'
  have hTc : c.p.tune.U*(t/c.u) ∈ Icc (0.2:ℝ) 0.75 := by
    simpa only [hU,mul_div_cancel₀ _ hu] using ht
  have hF := c.p.fastLift_cell c.n (t/c.u) hTc
  have hV := c.localV_agrees ht
  rw [← hV,hU] at hF
  simpa only [physicalFast,physicalSample,CenterData.cellLift,c.u_align,add_div] using hF

theorem localW_physical (c : CellIndex hw A) (l : ℝ) {t : ℝ} (ht : t ∈ Icc (0.2:ℝ) 0.75) :
    c.localW l t=c.p.anglePath (c.physicalW l t) := by
  unfold localW localInner physicalW ProfileIndex.innerDisplacement physicalQ
  rw [c.localAngles_exact ht]
  rw [c.p.innerProfile_trace smoothShapes (fun y => 1+c.index.qFast y) l (c.physicalFast t)]
  exact (c.p.anglePath_add _ _).symm

theorem physicalW_shift (c : CellIndex hw A) (h : c.index.CellSmall) {l : ℝ}
    (hl : l=0 ∨ l=1) (t : ℝ) :
    |c.physicalW l t-c.physicalFast t| * c.u ≤ 0.001 := by
  have he : c.physicalW l t-c.physicalFast t=
      c.index.innerDisplacement l (c.p.anglePath (c.physicalFast t)) := by
    unfold physicalW physicalQ ProfileIndex.innerDisplacement
    rw [c.p.innerProfile_trace smoothShapes (fun y => 1+c.index.qFast y) l (c.physicalFast t)]
    ring
  rw [he]
  rcases hl with rfl|rfl
  · exact (h.shift _).1
  · exact (h.shift _).2

theorem active_phase_chart (c : CellIndex hw A) (h : c.index.CellSmall) {t l : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (hl : l=0 ∨ l=1)
    (hY : c.p.innerMask smoothShapes (c.physicalFast t)≠0)
    (hBD : c.p.outerMask smoothShapes (c.physicalW l t)≠0) :
    t ∈ Ioo (0.295:ℝ) 0.655 ∧ CellChartData c.p c.ell c.n (c.localV t) := by
  have hF : fastMask ((c.p.cells.U:ℝ)*c.physicalFast t) ≠ 0 := by
    intro hF
    exact hY (show chartMask (c.p.innerY smoothShapes (c.physicalFast t))*
      fastMask ((c.p.cells.U:ℝ)*c.physicalFast t)=0 from mul_eq_zero.mpr (Or.inr hF))
  have hY' : chartMask (c.p.innerY smoothShapes (c.physicalFast t))≠0 := by
    intro hY'
    exact hY (show chartMask (c.p.innerY smoothShapes (c.physicalFast t))*
      fastMask ((c.p.cells.U:ℝ)*c.physicalFast t)=0 from mul_eq_zero.mpr (Or.inl hY'))
  rw [c.u_align,c.physicalFast_scaled] at hF
  obtain ⟨hT,hUfast⟩ := active_fast_interval ht (h.fast t) hF
  have ht' : t ∈ Icc (0.2:ℝ) 0.75 := ⟨by linarith only [hT.1],by linarith only [hT.2]⟩
  have hz := c.physicalFast_cell ht'
  have hp : 0 < c.u := by rw [← c.u_align]; exact_mod_cast c.p.cells.Upos
  have huw : |(c.p.cells.U:ℝ)*c.localV t| ≤ 1 := by
    rw [c.u_align,localV,mul_div_cancel₀ _ hp.ne',
      fastCoordinate,boundedClock_on ⟨ht.1.le,ht.2⟩]
    exact abs_le.mpr ⟨by linarith only [hUfast.1],by linarith only [hUfast.2]⟩
  have hw := c.physicalW_shift h hl t
  have hAxis (b : ℝ) (hb : |b| ≤ c.u) : |b*c.physicalW l t-b*c.physicalFast t| ≤ 0.002 := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ((by
      simpa only [mul_comm] using hw : c.u*|c.physicalW l t-c.physicalFast t|≤0.001).trans (by norm_num))
  have hdy : |(c.p.cells.D:ℝ)*c.physicalFast t-(c.p.cells.D:ℝ)*c.n/c.p.cells.U| ≤ 0.002 := by
    rw [hz,CenterData.cellLift]
    have hD : 0 ≤ (c.p.cells.D:ℝ) := by exact_mod_cast c.p.cells.Dpos.le
    rw [show (c.p.cells.D:ℝ)*((c.n:ℝ)/c.p.cells.U+c.localV t)-(c.p.cells.D:ℝ)*c.n/c.p.cells.U=
        (c.p.cells.D:ℝ)*c.localV t by ring,abs_mul,abs_of_nonneg hD]
    have hBound : |c.localV t| ≤ 1/c.u := by
      rw [le_div_iff₀ hp]
      simpa only [c.u_align,abs_mul,abs_of_pos hp,mul_comm] using huw
    exact (mul_le_mul_of_nonneg_left hBound hD).trans
      ((le_of_eq (by ring)).trans (h.D.trans (by norm_num)))
  have hF : (c.p.cells.U:ℝ)*c.localV t ∈ Ioo (0.3:ℝ) 0.65 := by
    rwa [c.u_align,localV,mul_div_cancel₀ _ hp.ne',fastCoordinate,boundedClock_on ⟨ht.1.le,ht.2⟩]
  have hmm : |(c.p.cells.U:ℝ)*c.localV t/c.p.cells.m| ≤ 0.006 := by
    have hm : 0 < (c.p.cells.m:ℝ) := by exact_mod_cast c.p.cells.mpos
    rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]
    exact huw.trans (by linarith only [h.m])
  have hBD₁ : chartMask ((c.p.cells.B:ℝ)*c.physicalW l t)≠0 := fun H =>
    hBD (show chartMask ((c.p.cells.D:ℝ)*c.physicalW l t)*
      chartMask ((c.p.cells.B:ℝ)*c.physicalW l t)=0 from mul_eq_zero.mpr (Or.inr H))
  have hBD₂ : chartMask ((c.p.cells.D:ℝ)*c.physicalW l t)≠0 := fun H =>
    hBD (show chartMask ((c.p.cells.D:ℝ)*c.physicalW l t)*
      chartMask ((c.p.cells.B:ℝ)*c.physicalW l t)=0 from mul_eq_zero.mpr (Or.inl H))
  have hDAxis : |(c.p.cells.D:ℝ)| ≤ c.u := by
    simpa [LiftParameters.axes] using c.index.exact_axes_bound 1
  have hBAxis : |(c.p.cells.B:ℝ)| ≤ c.u := by
    simpa [LiftParameters.axes] using c.index.exact_axes_bound 0
  exact ⟨hT,active_cell_charts c.p c.n (c.localV t) (c.physicalW l t)
    (hz ▸ hdy) (hz ▸ hAxis _ hDAxis) (hz ▸ hAxis _ hBAxis)
    h.BD hF hmm hBD₂ hBD₁ (hz ▸ hY')⟩

end CellIndex
end KAM.III.History.LoudPhase
