import KAM.I.NewtonReal
import KAM.I.NewtonExact

/-! Descent to the real locus through all Newton iterates and at the limit. -/
namespace KAM.I.Newton
open Strip Filter Topology
open scoped ComplexConjugate

variable {r s τ C γ e ω R : ℝ} {F u U w : Strip.Seq}

theorem real_jacobi (h : RealSeq u) (ω : ℝ) : RealSeq (jacobi ω u) := by
  have hh := unit_real.plus h.differentiated
  exact hh.times (hh.translated ω)

theorem real_source (hp : 0 ≤ R) (hF : Force F) (hu : Mem R u)
    (hf : RealSeq F) (hr : RealSeq u) (ω : ℝ) : RealSeq (source ω F u) := by
  have h₁ := ((hr.translated ω).minus hr).plus ((hr.translated (-ω)).minus hr)
  have h₂ := h₁.minus (hf.composed hr hp hu (hF.1 _))
  exact ((unit_real.plus hr.differentiated).times h₂).opposite

theorem real_wave (hp : 0 ≤ R) (hF : Force F) (hu : Mem R u) (hd : Mem R (D u))
    (hf : RealSeq F) (hr : RealSeq u) (h : FluxData ω R F u w) : RealSeq w := by
  obtain ⟨b,hb,_,hi,_,rfl⟩ := h
  have ha := mem_slope hd
  have hm := (ha.product (ha.translate_bound ω).1 hp).1
  have hbr := (real_jacobi hr ω).inverted hp hm hb hi
  exact (hbr.adjust ((real_source hp hF hu hf hr ω).solved_minus ω)).solved_plus ω

theorem real_recenter (hr : RealSeq u) : RealSeq (recenter u) := by
  apply RealSeq.minus
  · intro i
    have h : conj (-u 0) = -u 0 := by rw [map_neg,hr.mean_real]
    simp [shift,wave_flip _ h,hr i]
  · intro i
    simp [spike,apply_ite,hr.mean_real]
    split <;> simp_all

theorem Trace.real (h : Trace ω r s F u U) (hp : 0 ≤ r) (hs : 0 < s)
    (hF : Force F) (hu : Mem (inputWidth r s) u) (hd : Mem (inputWidth r s) (D u))
    (hf : RealSeq F) (hr : RealSeq u) : RealSeq U := by
  obtain ⟨w,hw,hm,hdw,hb,hsw,v,hv,hsv,he,rfl⟩ := h
  have h₁ : Width r s+s+s+s ≤ inputWidth r s := by unfold inputWidth; linarith
  have h₂ : 0 ≤ Width r s+s+s+s := by unfold Width; linarith
  have hwr := real_wave h₂ hF (hu.restrict h₁).1 (hd.restrict h₁).1 hf hr hw
  have h₃ : 0 ≤ r+s+s := by linarith
  have hvr := inverse_real_fixed (R := s) h₃ hm hdw hsw hb hwr hv hsv he
  exact real_recenter (hvr.plus (hr.composed hvr h₃ hv
    (hu.restrict (by unfold inputWidth Width; linarith)).1))

theorem Advance.real {n : ℕ} (h : Advance ω τ C r s e F n u U)
    (a : Setup ω τ γ C r s e F) (b : State ω τ C r s e F n u)
    (hf : RealSeq F) (hr : RealSeq u) : RealSeq U := by
  apply h.trace_step.real (a.radius.trans (width_lower a.loss_pos _).le)
    (loss_pos a.loss_pos n) a.force _ _ hf hr
  · rw [width_succ]; exact b.mem
  · rw [width_succ]; exact b.deriv

theorem Produced.real (h : Produced ω τ C r s e F u U) (a : Setup ω τ γ C r s e F)
    (hf : RealSeq F) (hr : RealSeq u) : RealSeq U := by
  obtain ⟨V,rfl,hV,ha,ht⟩ := h
  have hv (i) : RealSeq (V i) := by
    induction i with
    | zero => exact hr
    | succ n ih => exact (ha n).real a (hV n) hf ih
  intro i
  exact tendsto_nhds_unique (ht (-i)) ((continuous_star.continuousAt.tendsto.comp (ht i)).congr
    (fun n => (hv n i).symm))

end KAM.I.Newton
