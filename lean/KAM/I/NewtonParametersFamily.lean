import KAM.I.NewtonParameters
import KAM.I.NewtonDescent

/-! A single holomorphic selection with all the one-step estimates. -/
noncomputable section
namespace KAM.I.Newton
open Strip Parameters
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {u F : E → Strip.Seq} {e : E → ℝ} {ω τ γ r s J : ℝ}

theorem step_parameters
    (ho : IsOpen S) (hr : 0 ≤ r) (hs : 0 < s) (hτ : 0 ≤ τ)
    (hg : 0 < γ) (hd : dioph ω τ γ) (hu : Joint S u) (hf : Joint S F)
    (hF : ∀ z ∈ S, FiniteBand (F z) ∧ F z 0 = 0)
    (ha : ∀ z ∈ S, Approx ω (inputWidth r s) (e z) (F z) (u z))
    (hc : SingleCost ω s J) (hJ : 0 < J)
    (hw : inputWidth r s ≤ 1) (he : ∀ z ∈ S, 40 * J^2 * e z ≤ s) :
    ∃ U : E → Strip.Seq, Joint S U ∧
      DifferentiableOn ℂ (fun z => weighted r (U z)) S ∧
      DifferentiableOn ℂ (fun z => weighted r (D (U z))) S ∧
      ∀ z ∈ S, Trace ω r s (F z) (u z) (U z) ∧
        (RealSeq (F z) → RealSeq (u z) → RealSeq (U z)) ∧
        U z 0 = 0 ∧ Mem r (U z) ∧ Mem r (D (U z)) ∧
        (∀ V, Costs ω (inputWidth r s) s V →
          size r (U z-u z) ≤ 120 * V^2 * e z ∧
          size r (D (U z) - D (u z)) ≤ s⁻¹ * (120 * V^2 * e z)) ∧
        ∀ w ∈ tube r, ‖Flux.defect (ω:ℂ) (eval (F z)) (lift (U z)) w‖ ≤
          16040 * s⁻¹ * J^2 * (e z)^2 := by
  classical
  have hcs := costs_of_single hs (by rw [inputWidth_eq]; linarith) hw hJ.le hc
  have hforce (z) (hz : z ∈ S) := (hF z hz).1.force (hF z hz).2
  have h (z) (hz : z ∈ S) := step hr hs hτ hg hd (hforce z hz) (ha z hz) hcs (he z hz)
  choose! U hU using h
  have hm (z) (hz : z ∈ S) : e z ≤ s/(40*J^2) :=
    (le_div_iff₀' (by positivity)).mpr (he z hz)
  obtain ⟨h₁,h₂,h₃⟩ := hol_step_parameters (U := U) ho hr hs hτ hg hd hu hf hF ha
    (fun z hz => (hU z hz).1) hc hJ.le hw hm
  refine ⟨U,h₁,h₂,h₃,?_⟩
  intro z hz
  have ht := (hU z hz).1
  exact ⟨ht,ht.real hr hs (hforce z hz) (ha z hz).mem (ha z hz).deriv,(hU z hz).2⟩

end KAM.I.Newton
