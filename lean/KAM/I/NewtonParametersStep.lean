import KAM.I.NewtonParametersBound
import KAM.I.NewtonParametersSize
import KAM.I.NewtonParametersChart

/-! Analytic dependence of one Newton correction on complex parameters. -/
noncomputable section
namespace KAM.I.Newton
open Strip Parameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {u F U : E → Strip.Seq} {e : E → ℝ} {ω τ γ r s J N : ℝ}

theorem Parameters.FiniteBand.force {a : Strip.Seq} (h : FiniteBand a) (hz : a 0 = 0) :
    Force a := by
  obtain ⟨n,hn⟩ := h
  apply finite_force (s := Wiener.indices n) _ hz
  intro k hk
  exact hn _ (by simpa only [Wiener.mem_indices,not_le] using hk)

theorem hol_step_lines
    (ho : IsOpen S) (hr : 0 ≤ r) (hs : 0 < s) (hτ : 0 ≤ τ)
    (hg : 0 < γ) (hd : dioph ω τ γ) (hu : Lines S u) (hf : Lines S F)
    (hF : ∀ z ∈ S, FiniteBand (F z) ∧ F z 0 = 0)
    (ha : ∀ z ∈ S, Approx ω (inputWidth r s) (e z) (F z) (u z))
    (hi : ∀ z ∈ S, Trace ω r s (F z) (u z) (U z))
    (hc : SingleCost ω s J) (hJ : 0 ≤ J)
    (hw : inputWidth r s ≤ 1) (he : ∀ z ∈ S, e z ≤ N) :
    Lines S U := by
  intro y v k z hz
  obtain ⟨T,hT,ht,hm,M,hM⟩ := local_bound (ho.preimage (line_diff y v).continuous)
    (hf y v) (fun w hw => (hF _ hw).1) hz 2
  have h := hol_step (e := e ∘ line y v) (u := u ∘ line y v) (U := U ∘ line y v)
    hT hr hs hτ hg hd (fun i => (hu y v i).mono hm) (fun i => (hf y v i).mono hm)
    (fun w hw => (hF _ (hm hw)).1.force (hF _ (hm hw)).2) hM (fun _ hw => ha _ (hm hw))
    (fun _ hw => hi _ (hm hw)) hc hJ hw (fun _ hw => he _ (hm hw))
  exact ((h k).differentiableAt (hT.mem_nhds ht)).differentiableWithinAt
