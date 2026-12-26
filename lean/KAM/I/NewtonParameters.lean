import KAM.I.NewtonParametersStep

/-! Joint parameter dependence in the actual strip Wiener norms. -/
noncomputable section
namespace KAM.I.Newton
open Strip Parameters
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {u F U : E → Strip.Seq} {e : E → ℝ} {ω τ γ r s J N : ℝ}

theorem hol_step_parameters
    (ho : IsOpen S) (hr : 0 ≤ r) (hs : 0 < s) (hτ : 0 ≤ τ)
    (hg : 0 < γ) (hd : dioph ω τ γ) (hu : Joint S u) (hf : Joint S F)
    (hF : ∀ z ∈ S, FiniteBand (F z) ∧ F z 0 = 0)
    (ha : ∀ z ∈ S, Approx ω (inputWidth r s) (e z) (F z) (u z))
    (hi : ∀ z ∈ S, Trace ω r s (F z) (u z) (U z))
    (hc : SingleCost ω s J) (hJ : 0 ≤ J)
    (hw : inputWidth r s ≤ 1) (he : ∀ z ∈ S, e z ≤ N) :
    Joint S U ∧
      DifferentiableOn ℂ (fun z => weighted r (U z)) S ∧
      DifferentiableOn ℂ (fun z => weighted r (D (U z))) S := by
  have hl := hol_step_lines ho hr hs hτ hg hd hu.lines hf.lines hF ha hi hc hJ hw he
  have hb (z) (hz : z ∈ S) := output hr hs (ha z hz) (hi z hz)
  have hD : Lines S (fun z => D (U z)) := fun y v => (hl y v).derivative
  refine ⟨hl.joint ho (by positivity : 0 ≤ r+s/2) hb,hl.weighted ho (half_pos hs) hb,
    hD.weighted (B := (s/4)⁻¹ * (6*s+1/16)) ho (by positivity : 0 < s/4) ?_⟩
  intro z hz
  have h := (hb z hz).1.derivative (by positivity : 0 < s/4)
  rw [show r+s/2-s/4 = r+s/4 by ring] at h
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (hb z hz).2 (by positivity))⟩

end KAM.I.Newton
