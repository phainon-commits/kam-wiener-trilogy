import KAM.I.JacobiInverse
import KAM.I.JacobiKernel
import KAM.I.NewtonHolFlux

/-! Identification of the analytic parameter derivative with the normalized
two-inversion response. -/
noncomputable section
namespace KAM.I.Newton
open Strip Filter Topology

variable {S : Set ℂ} {ρ M ω : ℝ} {u : ℂ → Strip.Seq} {z : ℂ} {F G b : Strip.Seq}

theorem Hol.identify (h : Hol S u) (ho : IsOpen S) (hr : 0 < ρ)
    (hb : Bound S ρ M u) (hz : z ∈ S) (hF : Force F) (hG : Force G)
    (hs : ∀ w ∈ S, Solution ω ρ (F + (w-z) • G) (u w))
    (hi : Irrational ω) (hm : Mem 0 b) (ha : conv (jacobi ω (u z)) b = unit)
    (hn : b 0 ≠ 0) :
    tangent u z = JacobiResponse ω (u z) b (compose G (u z)) := by
  have h₀ : Solution ω ρ F (u z) := by simpa using hs z hz
  have hu := (h₀.mem.restrict hr.le).1
  have hg := (compose_bound hu le_rfl (hG.1 _)).1
  have hd := mem_slope (h₀.deriv.restrict hr.le).1
  have hv := h.tangent_mem ho hr hb hz
  have he (x : ℝ) :
      linearized ω F (u z) (tangent u z) x = eval (compose G (u z)) x := by
    rw [eval_compose hu (hG.1 _) (z := x) (by simp)]
    exact h.linearized_eq ho hr hb hz hF hG hs x
  obtain ⟨w,hw,hv',hq⟩ := to_flux hd hm ha hv hg (h₀.slope_equation hr hF) he
  have hmean : tangent u z 0 = 0 := by
    have hx : (fun w => u w 0) =ᶠ[𝓝 z] (fun _ => 0) :=
      by filter_upwards [ho.mem_nhds hz] with w hw; exact (hs w hw).normalized
    exact ((hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq hx).deriv
  exact (recover_normalized hi hd hm ha hn hmean hw hv' hq).symm

theorem Hol.affine_derivative (h : Hol S u) (ho : IsOpen S) (hr : 0 < ρ)
    (hz : z ∈ S) (hF : Force F) (hG : Force G)
    (hs : ∀ w ∈ S, Solution ω ρ (F + w • G) (u w))
    (hi : Irrational ω) (hm : Mem ρ b) (ha : conv (jacobi ω (u z)) b = unit)
    (hn : 1/2 ≤ ‖b 0‖) (i : ℤ) :
    HasDerivAt (fun w => u w i) (JacobiResponse ω (u z) b (compose G (u z)) i) z := by
  have hb : Bound S ρ (1/16) u := fun w hw =>
    ⟨(hs w hw).mem,(norm_by_derivative (hs w hw).deriv
      (hs w hw).normalized).trans (hs w hw).small⟩
  have hF' : Force (F + z • G) :=
    ⟨fun r => ((hF.1 r).add ((hG.1 r).scale z).1).1,by simp [hF.2,hG.2]⟩
  have h' (w) (hw : w ∈ S) : Solution ω ρ (F + z • G + (w-z) • G) (u w) := by
    rw [add_assoc,← add_smul,add_sub_cancel]
    exact hs w hw
  rw [← h.identify ho hr hb hz hF' hG h' hi (hm.restrict hr.le).1 ha
    (norm_pos_iff.mp (by linarith))]
  exact ((h i).differentiableAt (ho.mem_nhds hz)).hasDerivAt

end KAM.I.Newton
