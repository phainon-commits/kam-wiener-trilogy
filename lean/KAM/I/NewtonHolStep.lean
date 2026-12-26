import KAM.I.NewtonHolFlux
import KAM.I.NewtonExact

/-! The analytic correction on an open complex parameter domain. -/
noncomputable section
namespace KAM.I.Newton
open Strip

variable {S : Set ℂ} {r s M N ω J : ℝ} {u U F : ℂ → Strip.Seq}

theorem Hol.recentered (h : Hol S u) : Hol S (fun z => recenter (u z)) := by
  intro i
  have hw := ((differentiableOn_const (mode i)).mul (h 0).neg).cexp
  have ht : DifferentiableOn ℂ (fun z => spike 0 (u z 0) i) S := by
    by_cases hi : i = 0
    · simpa [spike,hi] using h 0
    · simp [spike,hi,differentiableOn_const]
  exact (hw.mul (h i)).sub ht

theorem hol_step {e : ℂ → ℝ} {τ γ : ℝ}
    (ho : IsOpen S) (hr : 0 ≤ r) (hs : 0 < s) (hτ : 0 ≤ τ)
    (hg : 0 < γ) (hd : dioph ω τ γ) (hu : Hol S u) (hf : Hol S F)
    (hF : ∀ z ∈ S, Force (F z)) (h₃ : Bound S 2 M F)
    (ha : ∀ z ∈ S, Approx ω (inputWidth r s) (e z) (F z) (u z))
    (hi : ∀ z ∈ S, Trace ω r s (F z) (u z) (U z))
    (hc : SingleCost ω s J) (hJ : 0 ≤ J)
    (hw : inputWidth r s ≤ 1) (he : ∀ z ∈ S, e z ≤ N) :
    Hol S U := by
  obtain ⟨w,h⟩ := select_on
    (show ∀ z ∈ S, ∃ w, FluxData ω (Width r s+s+s+s) (F z) (u z) w ∧
      InverseData r s (u z) w (U z) from hi)
  have hR : 0 < Width r s+s+s+s := by unfold Width; linarith
  have hw' := hol_wave ho hR hs hτ hg hd hu hf hF
    (h₃.narrow (by unfold inputWidth at hw; linarith)) ha
    (fun z hz => (h z hz).1) hc hJ hw he
  have hdw (z) (hz : z ∈ S) := (h z hz).2
  obtain ⟨v,hv⟩ := select_on (show ∀ z ∈ S, ∃ v, Mem (r+s+s) v ∧ size (r+s+s) v ≤ s ∧
    compose (w z) v = v ∧ U z = recenter (candidate (u z) v)
    from fun z hz => (hdw z hz).2.2.2.2)
  have hpb : 0 < r+s+s := by linarith
  have hb : Bound S (r+s+s) s v := fun z hz => ⟨(hv z hz).1,(hv z hz).2.1⟩
  have hv' := hol_inverse ho hpb hs.le hw'
    (fun z hz => ⟨(hdw z hz).1,(hdw z hz).2.2.2.1⟩)
    (fun z hz => ⟨(hdw z hz).2.1,(hdw z hz).2.2.1⟩) hb
    (fun z hz => (hv z hz).2.2.1)
  have hx : Bound S (inputWidth r s) (1/16) u := fun z hz =>
    ⟨(ha z hz).mem,(norm_by_derivative (ha z hz).deriv
      (ha z hz).normalized).trans (ha z hz).small⟩
  have ht := (hv'.plus (hu.composed hv' ho hpb hx hb hs.le
    (by rw [inputWidth_eq]; linarith))).recentered
  exact fun i => (ht i).congr (fun z hz => congrFun (hv z hz).2.2.2 i)

end KAM.I.Newton
